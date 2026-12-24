import Rule30.Period20MemoryRead

/-! A clock-free first reply on seven adjacent sites moving east at one site per tick. The output is the sum modulo four of twice the stored bit and three times the delay parameter. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def phase (b : Bool) := 10*b.toNat
def seed (b go : Bool) (k : Nat) : Row := fun j =>
  if go=true ∧ j=pos k then false else row (phase b) j

def answer (b : Bool) (k : Nat) : Fin 4 := ⟨(2*b.toNat+3*k)%4,by omega⟩

def First (x : Row) (t : Nat) (i : Fin 4) : Prop :=
  appears (frame x t) i ∧ ∀s<t,¬sees (frame x s)

theorem First.unique {x : Row} {t s : Nat} {i j : Fin 4} (p : First x t i)
    (q : First x s j) : t=s ∧ i=j := by
  have a : ¬t<s := fun h => q.2 t h ⟨i,p.1⟩
  have b : ¬s<t := fun h => p.2 s h ⟨j,q.1⟩
  have e : t=s := by omega
  subst s
  exact ⟨rfl,uniqueCode p.1 q.1⟩

variable (b go : Bool) (k t : Nat)

theorem idle : seed b false k=row (phase b) := by
  funext j
  simp [seed]

theorem armed : Waiting (seed b true k) (phase b) k := by
  refine ⟨by unfold phase;omega,?_,?_,?_⟩
  · intro j h
    rw [seed,if_neg (by omega : ¬(true=true ∧ j=pos k))]
  · simp [seed]
  rw [seed,if_neg (by omega : ¬(true=true ∧ pos k+1=pos k)),high _ _ (by unfold pos;omega)]
  dsimp only [east,pos,phase]
  exact decide_eq_true (by omega)

theorem installation (j : Int) :
    (j≤ -202 → seed b go k j=west 0 j) ∧
    (pos k<j → seed b go k j=east 0 j) := by
  unfold seed
  constructor
  · intro l
    rw [if_neg (fun p => by unfold pos at p;omega),low _ _ l]
    unfold west phase
    rw [show (j-↑(10*b.toNat:Nat))%2=(j-↑(0:Nat))%2 by omega]
  intro l
  rw [if_neg (by omega : ¬(go=true ∧ j=pos k)),high _ _ (by unfold pos at l;omega)]
  dsimp only [east,phase]
  rw [show (j-27-2*↑(10*b.toNat:Nat))%5=(j-27-2*↑(0:Nat))%5 by omega]

theorem pin (j : Int) : seed b true k j≠seed b false k j ↔ j=pos k := by
  by_cases a : j=pos k
  · subst j
    rw [(armed b k).first,idle,high _ _ (by unfold pos;omega)]
    dsimp only [east,phase,pos]
    rw [decide_eq_true (by omega)]
    simp
  simp [seed,a]

theorem ready : digit (phase b+15*k)=answer b k := by
  apply Fin.ext
  dsimp [digit,phase,answer]
  omega

theorem hidden (j : Int) (a : j≤ -202) (h : go=true → t≤15*k) :
    frame (seed b go k) t j=west t j := by
  have e : frame (seed b go k) t j=row (phase b+t) j := by
    cases go
    · rw [idle,quiet]
    exact (armed b k).arrive.2 t (h rfl) j (by omega)
  rw [e,low _ _ a]
  unfold west phase
  rw [show (j-↑(10*b.toNat+t:Nat))%2=(j-↑t)%2 by omega]

theorem silent : ¬sees (frame (seed b false k) t) := by
  rw [idle,quiet]
  exact clear _

theorem first : First (seed b true k) (15*k+5) (answer b k) := by
  obtain ⟨h,q⟩ := (armed b k).arrive
  obtain ⟨p,u⟩ := h.fires
  rw [ready] at p
  refine ⟨by rw [Ruler.add];exact p,?_⟩
  intro t l
  by_cases a : t≤15*k
  · rintro ⟨i,g⟩
    refine clear (phase b+t) ⟨i,?_⟩
    intro r v
    change r<7 at v
    rw [←q t a _ (by omega)]
    exact g r v
  have e := u (t-15*k) (by omega)
  rwa [←Ruler.add,show 15*k+(t-15*k)=t by omega] at e

theorem response (i : Fin 4) :
    First (seed b go k) t i ↔ go=true ∧ t=15*k+5 ∧ i=answer b k := by
  cases go
  · exact ⟨fun g => False.elim (silent b k t ⟨i,g.1⟩),fun h => False.elim (Bool.false_ne_true h.1)⟩
  constructor
  · exact fun g => ⟨rfl,g.unique (first b k)⟩
  rintro ⟨_,rfl,rfl⟩
  exact first b k

theorem present : (∃u,sees (frame (seed b go k) u)) ↔ go=true := by
  cases go
  · exact ⟨fun ⟨u,v⟩ => False.elim (silent b k u v),by simp⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,_,(first b k).1⟩⟩

end Rule30.Period20.Memory
