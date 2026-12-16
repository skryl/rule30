import Rule30.DoubleRelayBobbinTrackLatchStrobeRun

/-! Three facts about short intervals. A surviving high carries
at least four positions after it. Reading only an initial segment
leaves the untouched suffix ahead of the emitted word. The first
extra octal digit then has a constrained borrow. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart)
set_option Elab.async false

private def Pad (w : Word) := ∀i,w[i]?=some true → i+4<w.length

private theorem padded {n : Nat} {w : Word} (a : Triple.Aligned n w) : Pad w :=
  fun i p => (a.2 i p).1

private theorem append {u v : Word} (g : Pad u) (h : Pad v) : Pad (u++v) := by
  intro i r
  rw [List.length_append]
  by_cases b : i<u.length
  · rw [List.getElem?_append_left b] at r
    have := g i r
    omega
  rw [List.getElem?_append_right (by omega)] at r
  have := h _ r
  omega

private theorem production (P : Word) (i : Fin 8) : Pad ((table P).rules i) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  let c := (machine P).compile
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact padded (Triple.second (c.write false false))
  · exact padded (Triple.second (c.write false true))
  · exact padded (Triple.first (c.read false false))
  · exact padded (Triple.first (c.read false true))
  · exact padded (Triple.second (c.write true false))
  · exact padded (Triple.second (c.write true true))
  · exact padded (Triple.first (c.read true false))
  · exact padded (Triple.first (c.read true true))

private theorem step {P : Word} (x : CTS.Config (table P)) (h : Pad x.tape) :
    Pad (CTS.next x).tape := by
  rw [CTS.next]
  cases e : x.tape with
  | nil => exact h
  | cons b u =>
    have g : Pad u := by
      rw [e] at h
      intro i l
      have := h (i+1) (by simpa using l)
      rw [List.length_cons] at this
      omega
    cases b
    · exact g
    exact append g (production _ _)

theorem width {P v : Word} {H : Prop} (h : Emitter P v H) (i : Nat) :
    5≤(line (table P) (Weave.input v) i).length := by
  have a (j : Nat) : Pad (iterateSource CTS.next (initial P v) j).tape := by
    induction j with
    | zero => exact padded (Triple.first v)
    | succ j ih => rw [iter_next];exact step _ ih
  have p : ∀j,line (table P) (Weave.input v) j≠[] := h.ongoing
  have q := positive p i
  unfold Shape.highs at q
  obtain ⟨b,t⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp q)
  obtain ⟨t,r⟩ := List.mem_filter.mp t
  change b=true at r
  subst b
  obtain ⟨k,u⟩ := List.mem_iff_getElem?.mp t
  exact Nat.le_trans (by omega : 5≤k+4+1) (a i k u)

theorem octal (v : Word) (n : Nat) :
    Queue.body v/2^(3*n)=Queue.body (v.drop n) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    cases v with
    | nil => simp [Queue.body]
    | cons b v =>
      rw [show 3*(n+1)=3+3*n by omega,Nat.pow_add,←Nat.div_div_eq_div_mul,
          Queue.body,show (4+2*b.toNat+8*Queue.body v)/2^3=Queue.body v by
            cases b <;> simp [Bool.toNat] <;> omega,ih]
      rfl

theorem prefix_body (v : Word) (n : Nat) :
    Queue.body v=Queue.body (v.take n)+2^(3*n)*Queue.body (v.drop n) := by
  by_cases b : n≤v.length
  · have := Queue.append (v.take n) (v.drop n)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left b] at this
    exact this
  rw [List.take_of_length_le (by omega),List.drop_eq_nil_of_le (by omega)]
  simp [Queue.body]

theorem octal_digit (v : Word) :
    Queue.body v%16=0 ∨ Queue.body v%16=4 ∨ Queue.body v%16=6 := by
  cases v with
  | nil => exact Or.inl rfl
  | cons b v =>
    have := Queue.twice v
    rw [Queue.body]
    cases b <;> simp [Bool.toNat] <;> omega

theorem prefix_highs (u v : Word) (z : Nat) (l : u.length≤z)
    (a : Queue.body u%2^(3*z)=Queue.body v%2^(3*z)) :
    Shape.highs u≤Shape.highs v := by
  have g (w : Word) (k : w.length≤z) : Queue.body w<2^(3*z) :=
    Nat.lt_of_lt_of_le (Queue.bounded w) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt (g u l),prefix_body v z,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (g _ (by rw [List.length_take];omega))] at a
  have s : v.take z=u := by
    apply Queue.Fast.tape
    rw [←a,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Queue.bounded u)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [←List.take_append_drop z v,Shape.highs_add,s]
  omega

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem partial_gap (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat)
    (s : t-k≤(line p w k).length) :
    ∃m, factor (line p w k)*oddPart (2^e*(strobes p w t-strobes p w k))+
      Queue.body ((line p w k).take (t-k))+4 =
      2^(3*(t-k))*(4+2^(3*((line p w k).length-(t-k))+1)*m) := by
  let z := t-k
  let v := line p w k
  let x := iterateSource CTS.next (CTS.initial p w) k
  let u := Code.emit x.phase (v.take z)
  have c : line p w t=v.drop z++u := by
    have y := Code.passBy x.phase (v.take z) (v.drop z)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left s] at y
    change (iterateSource CTS.next (CTS.initial p w) t).tape=_
    rw [show t=k+z by unfold z;omega,Code.plus]
    exact congrArg CTS.Config.tape y
  have g := gap live l e
  rw [prefix_body (line p w k) (t-k),c,Queue.append,List.length_drop,
      Nat.mul_add _ _ 4,Nat.mul_add] at g
  refine ⟨Queue.body u/2,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc _ 2,Queue.twice,Nat.mul_add]
  unfold v z at g
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
