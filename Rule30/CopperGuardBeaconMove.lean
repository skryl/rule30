import Rule30.CopperGuardBeaconParse

/-!
Use the literal tap bit as the head in both the accepted word
and the wait calculation. The extra wait is independent of the
command and data. At every genuine row there is exactly one
possible move for nonempty and no move for empty.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Queue.Fast (Clock shape)
open Queue.Binary (Loaded capacity cost emit)
open Queue.Flare.Focus.Path (state live successor)

variable (c : Clock)

def Move (s : List Nat) (x : Row) (d : Nat) :=
  ∃ k w, let b := x (c.tap (k+1))
         parse c s.sum x k (b::w)=true ∧ d=Queue.Binary.wait c s x k b w+lag c k

def instant (p : Program) (w : Word) (k : Nat) := due c k (state p w k).tape

theorem initial (p : Program) (w : Word) (e : c.E=Queue.Binary.age 0 w) :
    instant c p w 0=bias c 0+c.E := by rw [e];rfl

theorem chosen {p : Program} (g : Loaded c p) {k : Nat} {b : Bool} {v : Word}
    (a : (b::v).length≤capacity c (Queue.Fast.raw p).length k) (d : Nat) :
    Move c (shape p) (c.row (due c k (b::v))) d ↔ d=cost p k b v+lag c k := by
  have width : (shape p).sum=(Queue.Fast.raw p).length := Queue.Fast.size _
  constructor
  · rintro ⟨j,y,h,l⟩
    rw [width] at h
    obtain ⟨rfl,h⟩ := (parsed c a _ _).mp h
    obtain ⟨h,rfl⟩ := List.cons.inj h
    rw [h,Queue.Binary.duration _ g] at l
    exact l
  intro e
  refine ⟨k,v,?_⟩
  dsimp only
  rw [rawHead,width,Queue.Binary.duration _ g]
  exact ⟨(parsed c a _ _).mpr ⟨rfl,rfl⟩,e⟩

theorem still (s : List Nat) (k d : Nat) :
    ¬Move c s (c.row (due c k [])) d := by
  rintro ⟨j,y,h,_⟩
  exact List.cons_ne_nil _ _ ((parsed c (u:=[]) (Nat.zero_le _) j _).mp h).2

theorem cross (p : Program) (k : Nat) (b : Bool) (v : Word) :
    due c k (b::v)+(cost p k b v+lag c k)=due c (k+1) (v++emit p k b) := by
  rw [due,due,nextBias,←(Queue.Binary.crossed ..).2]
  omega

variable {p : Program} {w : Word} {k : Nat}

theorem advance (g : Loaded c p) (e : c.E=Queue.Binary.age 0 w) (h : live p w (k+1)) :
    ∃ d, 0<d ∧ (∀ t, Move c (shape p) (c.row (instant c p w k)) t ↔ t=d) ∧
      instant c p w k+d=instant c p w (k+1) := by
  obtain ⟨phase,_,l⟩ := Queue.Binary.reaches (p:=p) (k:=k) e (fun i f => h i (by omega))
  have z : (state p w k).tape≠[] := h _ (Nat.lt_succ_self _)
  cases a : (state p w k).tape with
  | nil => contradiction
  | cons b v =>
    rw [a] at l
    rw [instant,instant,a,successor]
    have u : (CTS.next (state p w k)).tape=v++emit p k b := by
      cases b <;> simp [CTS.next,a,emit,Queue.production,phase]
    rw [u]
    exact ⟨_,Nat.add_pos_left (Queue.Binary.crossed p k b v).1 _,chosen c g l,cross c p k b v⟩

theorem enabled (g : Loaded c p) (e : c.E=Queue.Binary.age 0 w) (h : live p w k) :
    (∃ d, Move c (shape p) (c.row (instant c p w k)) d) ↔ ¬CTS.halted (state p w k) := by
  constructor
  · rintro ⟨d,m⟩ a
    rw [instant,show (state p w k).tape=[] from a] at m
    exact still c _ _ _ m
  intro z
  have a : live p w (k+1) := by
    intro i s
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ s) with rfl|l
    · exact z
    exact h i l
  obtain ⟨d,_,m,_⟩ := advance c g e a
  exact ⟨d,(m d).mpr rfl⟩

end Rule30.Copper.GuardBeacon
