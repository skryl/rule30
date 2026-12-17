import Rule30.BobbinLogicProduction

/-! Every live controller computation, including each nonhalting
two-counter input to the fixed interpreter, repeatedly reaches a
phase-four word whose prospective output has large excess weight.
This uses the compiled trajectory, with no freely chosen probes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def Heavy (P : Word) (x : CTS.Config (Shape.table P)) :=
  ∀b,∃t u,iterateSource CTS.next x t=state P u [] ∧ 3*u.length+b<weight P u

def Rich (P : Word) (x : CTS.Config (Shape.table P)) :=
  ∀b,∃t u,iterateSource CTS.next x t=state P u [] ∧ 7*u.length+2*b<2*weight P u

theorem Rich.heavy {P : Word} {x : CTS.Config (Shape.table P)} (h : Rich P x) : Heavy P x := by
  intro b
  obtain ⟨t,u,e,g⟩ := h b
  exact ⟨t,u,e,by omega⟩

private theorem pair (P u : Word) : weight P (thin u.tail)≤weight P u := by
  induction u using thin.induct with
  | case1 => exact Nat.le_refl _
  | case2 a => exact Nat.zero_le _
  | case3 a b w ih =>
    have e : thin (a::b::w).tail=b::thin w.tail := by cases w <;> rfl
    rw [e]
    simp only [weight,List.flatMap_cons,List.length_append] at ih ⊢
    omega

theorem final (P w : Word) (h : Nat) (p : 0<P.length) (l : w.length%2^(h+2)=2^h) :
    ∃k u,iterateSource CTS.next (CTS.initial (Shape.table P) (Weave.input w)) k=state P u [] ∧
      2*u.length≤w.length+1 ∧ (Select P w h).length≤weight P u ∧
      k+8*u.length≤Timing.commands P w h := by
  have e : w.length=2^h*(4*(w.length/2^(h+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l,Nat.div_add_mod]
  obtain ⟨u,a,g,_⟩ := half_selection P w h _ e
  refine ⟨Weave.clock (machine P).compile (false,w) (h+1),u,?_,?_,?_⟩
  · have b := (machine P).reached (false,w) (h+1)
    rw [a] at b
    rw [state,List.append_nil]
    exact b
  · have v := Nat.le_mul_of_pos_left (4*(w.length/2^(h+2))+1) (Nat.two_pow_pos h)
    omega
  refine ⟨?_,?_⟩
  · have u' := selected P w h l
    rw [Weave.Machine.state,a,substitute] at u'
    have z : (thin u.tail).flatMap (emit P)=Select P w h := congrArg Prod.snd u'
    rw [←z]
    exact pair P u
  conv => rhs;rw [←Timing.exact_clock _ _ _ _ p e,Weave.clock,Weave.Machine.simulated,a,Weave.cost]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

variable {α : Type} (a : Alphabet α) (c : Controller α) {w : List α}

private theorem ratio :
    7*(a.size c+20*a.B)+12≤8*a.size c := by
  have h := a.capacity_min c
  have b := a.base
  have e := Nat.mul_le_mul_left (16*a.B) (show 10≤a.capacity c by omega)
  rw [Alphabet.size]
  omega

theorem mass {v t : List (Sym α)} (g : v.length*2≤t.length) :
    7*(a.raw c v).length+12*v.length≤4*(a.raw c t).length := by
  have h := a.tape_length_le c (a.program c) v
  rw [Alphabet.program_length] at h
  have e : t.length*a.size c≤(a.raw c t).length := by
    rw [Alphabet.raw,Alphabet.tape_length,Alphabet.program_length]
    omega
  have z := Nat.le_trans (Nat.mul_le_mul_right _ g) e
  rw [Nat.mul_assoc,Nat.mul_left_comm] at z
  have d := Nat.mul_le_mul_left v.length (ratio a c)
  rw [Nat.mul_add,Nat.mul_left_comm v.length 7,Nat.mul_left_comm v.length 8] at d
  rw [Alphabet.raw,Alphabet.raw]
  rw [Alphabet.raw] at z
  omega

theorem rich (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    (inf : ¬Halts (Track.step c) (·=[]) w) :
    Rich (a.program c) (a.first c w) := by
  intro b
  have alive (i : Nat) : iterateSource (Track.step c) w i≠[] := fun h => inf ⟨i,h⟩
  have live : kind c (iterateSource (Track.step c) w b)≠.halt := by
    intro e
    exact alive (b+1) (by rw [iter_next,Track.step,e])
  obtain ⟨s,v,h,p,d,_⟩ := a.expansion c ne safe b (alive b)
  obtain ⟨t,q,_⟩ := trace c (a.extra c) ne (safe b (alive b)) p
  obtain ⟨k,m,z⟩ := entry_case a c (iterateSource (Track.step c) w b)
  have f := a.end_offset c q
  rw [m,z] at f
  have y : Select (a.program c) (a.raw c v) k=a.raw c t := by
    have j := a.scan_live c q ((entry_live c _).mpr live)
    rw [Alphabet.scan,m,z] at j
    rw [Select,j,Alphabet.raw,Alphabet.restore]
  have posP : 0<(a.program c).length := by rw [a.program_length c];exact a.size_pos c
  obtain ⟨i,u,go,len,large,_⟩ := final (a.program c) _ _ posP (finish_mod f)
  refine ⟨s+i,u,?_,?_⟩
  · rw [Code.plus,h]
    exact go
  rw [y] at large
  have u' := mass a c (a.growth c q).1
  have g := Nat.le_trans (Nat.le_mul_of_pos_left (2^b) (Nat.succ_pos w.length)) d
  have pos : b<2^b := Nat.lt_two_pow_self
  omega

theorem richBinary {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    Rich (Binary.payload p) (CTS.initial (Binary.source p) (Binary.input p s)) := by
  obtain ⟨safe,ok⟩ := Weave.Counter.Small.correct p s
  exact rich (Weave.Counter.Small.symbols n) (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.nonempty p) safe (fun z => h (ok.mp z))

theorem richFixed {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    Rich Fixed.P (Fixed.beginState p s) :=
  richBinary Universal.program (Universal.initial p s) (fun z => h ((Universal.fixed p s).mp z))

theorem universal {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : ¬Halts (Two.step p) (Two.stopped p) s) :
    Heavy Fixed.P (Fixed.beginState p s) := (richFixed p s h).heavy

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
