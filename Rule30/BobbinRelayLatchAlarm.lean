import Rule30.BobbinRelayLatchFeed

/-!
Once a guard succeeds, its physical release persists through all
later batches, even an endless sequence of empty guard lists.
In the silent branch the same live bit comes back at every stage.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch
open HiddenTile.Holly
open HiddenTile.Holly.Home
set_option Elab.async false

variable {j k n : Nat} {s : Script} {b : Bool} {x : Row}

def rail (s : Script) : Feed
  | 0 => lift
  | k+1 => feed s k
def stamp (s : Script) (j : Nat) := anchor (elapsed s (j+1)+1)
def rings (s : Script) (b : Bool) (t : Nat) :=
  ∃j,t=stamp s j ∧ hit s b (j+1)=true
def switchAt (s : Script) (j : Nat) := period*(elapsed s j+2)+59462

theorem after (s : Script) (b : Bool) (k : Nat) :
    state (rail s) 0 (code b) (k+1)=state (feed s) 0 (seat b false) k := by
  induction k with
  | zero => exact held b
  | succ k ih => rw [state,ih,Nat.zero_add,rail,state,Nat.zero_add]

theorem reports (s : Script) (b : Bool) (k : Nat) :
    state (feed s) 0 (seat b false) k=4 ↔
      ∃j,k=elapsed s (j+1) ∧ hit s b (j+1)=true := by
  constructor
  · intro e
    obtain ⟨j,a,l⟩ := which s k
    by_cases h : elapsed s j=k
    · subst k
      rw [atStage] at e
      cases j with
      | zero => exact False.elim ((show seat b false≠4 by cases b <;> decide) e)
      | succ j =>
        refine ⟨j,rfl,?_⟩
        cases z : hit s b (j+1) with
        | true => rfl
        | false => rw [z] at e;cases b <;> contradiction
    rw [state_eq s b (Nat.le_of_lt l),stages,Counter.atRight a,done] at e
    rw [more] at l
    exact False.elim (silent _ _ _ _ (by change 0<k-elapsed s j;omega)
      (by change k-elapsed s j<_ ;omega) e)
  rintro ⟨j,rfl,h⟩
  rw [atStage,h];rfl

theorem trips (s : Script) (b : Bool) (t : Nat) :
    (∃k,t=anchor k ∧ state (rail s) 0 (code b) k=4) ↔ rings s b t := by
  constructor
  · rintro ⟨(_|k),rfl,e⟩
    · change code b=4 at e;cases b <;> contradiction
    rw [after,reports] at e
    obtain ⟨j,rfl,v⟩ := e
    exact ⟨j,rfl,v⟩
  rintro ⟨j,rfl,v⟩
  exact ⟨_,rfl,by rw [after,reports];exact ⟨j,rfl,v⟩⟩

theorem persistent (a : hit s b j=true) (l : j≤n) : hit s b n=true := by
  induction l with
  | refl => exact a
  | step _ ih => rw [hit,ih];rfl

theorem recurring (v : List Batch) (z : Batch) :
    Repeats (rail (eternal v z)) (elapsed (eternal v z) v.length+1) (stage z).length := by
  have h := periodic v z
  refine ⟨h.1,?_⟩
  rintro (_|i) g
  · omega
  rw [Nat.succ_add,rail,rail]
  exact h.2 _ (by omega)

theorem atPin (s : Script) (b : Bool) (j : Nat) (e : hit s b j=false) :
    state (rail s) 0 (code b) (elapsed s j+2)=Pages.store b false ∧
    rail s (elapsed s j+2)=Pages.swap := by
  have a := lookup s (j:=j) (k:=elapsed s j) (Nat.le_refl _) (grows s j)
  have f : feed s (elapsed s j)=reset := Option.some.inj (by rw [a,Nat.sub_self];rfl)
  have l := long (s j)
  have c := more s j
  have h := lookup s (j:=j) (k:=elapsed s j+1) (by omega) (by omega)
  constructor
  · rw [after,state,atStage,e,Nat.zero_add,f]
    cases b <;> rfl
  rw [rail]
  exact Option.some.inj (by rw [h,show elapsed s j+1-elapsed s j=1 by omega];rfl)

theorem signal (g : Aligned x (rail s) 0 (code b)) (t : Nat) :
    (found x t ↔ rings s b t) ∧ (detector.fires (run x t) ↔ rings s b t) := by
  rw [g.decode,g.detect,and_self]
  exact trips s b t

theorem returned (g : Aligned x (rail s) 0 (code b)) (e : hit s b j=false) :
    run x (switchAt s j) 4653=(!b) := by
  have h := g.stage (elapsed s j+2)
  rw [(atPin s b j e).1,(atPin s b j e).2] at h
  rw [switchAt,run_add]
  exact Pages.Switch.raw h

theorem latched (g : Aligned x (rail s) 0 (code b)) (a : hit s b j=true) (l : j≤n+1) :
    detector.fires (run x (stamp s n)) ∧
      run x (Home.mark (elapsed s (n+1)+1)) sensor=false := by
  have e := persistent a l
  refine ⟨(signal g _).2.mpr ⟨n,rfl,e⟩,?_⟩
  rw [g.pulse,after,atStage,e];rfl

end Rule30.ForwardLoom.Bobbin.Relay.Latch
