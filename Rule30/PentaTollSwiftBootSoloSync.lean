import Rule30.PentaTollSwiftBootSoloPhase

/-! A synchronization signal on the fixed site −5590 for every
open phase controller. Every launch carries ordinary, unbroken
period-101 stock during the observation window. A dark interval
precedes the launch. These facts hold for every eastern half-row. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home hiding anchor mark
open Rotor.Front.Pair.Compass (stock bit)
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

def Timed (x : Row) :=
  ∃v,Eye.Watch x v ∧ ∀k,v k≠2

theorem restored (p : Phase) (q : Bool) (u : East) (k : Nat) :
    ∃a w,run (Attach.board p.tape q u) (69537*k)=Attach.board p.tape a w := by
  induction k with
  | zero => exact ⟨q,u,rfl⟩
  | succ k ih =>
    obtain ⟨a,w,g⟩ := ih
    rw [Nat.mul_succ,run_add,g]
    exact ⟨_,_,p.step a w⟩

theorem timed (p : Phase) (q : Bool) (u : East) :
    Timed (run (Attach.board p.tape q u) 344) := by
  let x := Attach.board p.tape q u
  have g (k : Nat) : ∃a,Eye.Boarding (Toll.fixed (run (run x 344) (depart k))) p.tape a := by
    obtain ⟨a,w,f⟩ := restored p q u k
    rw [←run_add,show 344+depart k=69537*k+344+10270 by unfold depart period;omega,
      run_add,run_add,show x=Attach.board p.tape q u from rfl,f]
    exact ⟨_,p.transition a w⟩
  refine ⟨fun k=>Eye.launchState (g k).choose,⟨fun k=>?_⟩,?_⟩
  · exact ⟨p.tape,Or.inr ⟨_,rfl,(g k).choose_spec⟩⟩
  intro k
  dsimp only
  cases (g k).choose <;> decide

variable {x : Row}

theorem Timed.stock (h : Timed x) (k u : Nat) (l : u≤52117) :
    run x (anchor k+u) (-5590)=beat 1 u := by
  obtain ⟨v,w,r⟩ := h
  have a : label (seat (v k))≠0 := by
    intro g
    exact r k ((Toll.alarm _).mp (distinct _ _ g))
  rw [w.hears k u l,beat,beat,if_neg (by simp [a]),if_neg (fun h=>(by decide : (1:Holly.Value)≠0) h.1)]

theorem Timed.blank (h : Timed x) (k u : Nat) (l : 325≤u) (r : u≤905) :
    run x (depart k+u) (-5590)=false := by
  obtain ⟨v,w,_⟩ := h
  exact w.blank k l r

theorem harmonic (u v : Nat) (h : u%101=v%101) : beat 1 u=beat 1 v := by
  rw [beat,beat,if_neg (fun h=>(by decide : (1:Holly.Value)≠0) h.1),if_neg (fun h=>(by decide : (1:Holly.Value)≠0) h.1),Rotor.Front.Pair.Compass.stock,Rotor.Front.Pair.Compass.stock]
  exact bit.same (by omega)

set_option maxHeartbeats 8000000 in
theorem unique : ∀v : Fin 101,(∀j : Fin 8,beat 1 (v.val+(327+j.val))=beat 1 (327+j.val)) →
    v.val=0 := by
  decide +kernel

theorem high (j : Fin 31) : beat 1 (probe j)=true := by
  have h : probe j≠326 := by
    have := (highs j).1
    unfold probe
    omega
  have f := (highs j).2
  rw [beat,if_neg (by omega)] at f
  rw [beat,if_neg (by omega)]
  exact f

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Sync
