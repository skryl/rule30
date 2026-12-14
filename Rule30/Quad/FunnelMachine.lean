import Rule30.Quad.FunnelReport
import Rule30.Quad.Growth

/-!
The source is the complete, growing word at the start of a round.
The stationary instance detects either prescribed selector value.
No universality property of the source is assumed.
-/
namespace Rule30.Quad.Funnel
open Compact (Suffix Last)

def done (b : Bool) (a : Nat) := a.testBit 0=b

theorem low {a : Nat} {x : Row} (s : Suffix x 1 a) : a.testBit 0=x 1 := by
  simpa using s 0

def simulation (b : Bool) : Simulation (advance 1 0) (done b) (watch b) where
  Rel a x := Ready x 0 1 0 ∧ Suffix x 1 a
  finish := by
    rintro a x ⟨h,s⟩ z
    exact ⟨0,(home h b).mpr ((low s).symm.trans z)⟩
  advance := by
    rintro a x ⟨h,s⟩ z
    refine ⟨368,by decide,⟨h.next.1,h.advance s⟩,?_⟩
    intro i hi hit
    obtain ⟨e,t⟩ := (one h b i hi).mp hit
    subst i
    exact z ((low s).trans t)

theorem correct (b : Bool) (a : Nat) :
    Halts (advance 1 0) (done b) a ↔ (watch b).eventually (seed 1 0 a) :=
  (simulation b).correct ⟨prepared _ _ _,initial _ _ _⟩

theorem reports (b : Bool) (a t : Nat) :
    (watch b).fires (run (seed 1 0 a) t) ↔
      ∃ k, t=k*368 ∧ done b (history 1 0 a k) := by
  have eq (k : Nat) :
      (history 1 0 a k).testBit 0=run (seed 1 0 a) (k*368) 1 := by
    have s := replay 1 0 a k
    rw [show origin 0 0 k+1=1 by simp [origin]] at s
    exact low s
  rw [timed (prepared _ _ _)]
  constructor
  · rintro ⟨h,u⟩
    exact ⟨t/368,by omega,(eq _).trans (by rwa [show t/368*368=t by omega])⟩
  rintro ⟨k,rfl,h⟩
  exact ⟨by omega,(eq k).symm.trans h⟩

/-- The final one makes even trailing zeros in the input significant. -/
def pack : List Bool → Nat
  | [] => 1
  | b::bs => b.toNat+2*pack bs

private theorem positive (w : List Bool) : 0<pack w := by
  induction w with
  | nil => decide
  | cons _ _ ih => rw [pack];omega

theorem pack_injective {u v : List Bool} (h : pack u=pack v) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => have := positive v;rw [pack,pack] at h;omega
  | cons a u ih =>
    cases v with
    | nil => have := positive u;rw [pack,pack] at h;omega
    | cons b v =>
      rw [pack,pack] at h
      have e : a=b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      rw [e] at h
      rw [e,ih (show pack u=pack v by omega)]

def make (w : List Bool) := seed 1 0 (pack w)

def encoding (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => wire 1 0 (k+i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 1-k
  data w := List.ofFn fun i : Fin (k+1+(pack w).log2) => make w (1-k+i.val)

private theorem wrap {k p : Nat} (hp : 0<p)
    (e : ∀ i≥k, wire 1 0 (i+p)=wire 1 0 i) (n : Nat) :
    wire 1 0 (k+n)=wire 1 0 (k+n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j p
    rw [h] at u
    rw [show k+n=k+j+p by omega,e _ (by omega),ih j (by omega),u]

theorem physical (k p : Nat) (hp : 0<p)
    (e : ∀ i≥k, wire 1 0 (i+p)=wire 1 0 i) (w : List Bool) :
    (encoding k p hp).row w=make w := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp e,make,seed,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [make,blank _ _ _ i (by omega)]
  simp [Period.read]

theorem encoded :
    ∃ k p : Nat, ∃ hp : 0<p, k+p ≤ (device 1 0).state.count ∧
      ∀ w b, (simulation b).Rel (pack w) ((encoding k p hp).row w) := by
  obtain ⟨k,p,hp,bd,e⟩ := (device 1 0).periodic
  refine ⟨k,p,hp,bd,fun w b => ?_⟩
  rw [physical k p hp e]
  exact ⟨prepared _ _ _,initial _ _ _⟩

end Rule30.Quad.Funnel
