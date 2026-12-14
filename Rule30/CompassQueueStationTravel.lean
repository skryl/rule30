import Rule30.CompassQueueStationChoice

/-!
Positive witnesses for the original Queue commands on the altered
board. An arbitrary number of initial zeros may precede or follow the
selected position. A generated one can make any prescribed number of
further generations before reaching the selected slot.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station
open Pulse (Word)

theorem Travel.join {p : CTS.Program} {x : Row} {a b s t : Nat}
    (h : Travel p x a s) (g : Travel p ((panel p).after x s) b t) :
    Travel p x (a+b) (s+t) := by
  induction h with
  | start =>
    rw [Nat.zero_add,Nat.zero_add]
    rwa [Panel.origin] at g
  | next e _ ih =>
    rw [Panel.plus] at g
    rw [Nat.succ_add,Nat.add_assoc]
    exact .next e (ih g)

namespace Choice

variable {x : Row} {j i : Nat}

theorem zero (w : Word) (h : Same q i x (q.deck j (false::w))) (l : j+2≤i) :
    Event repeatOne.size (data repeatOne).length x false (skip j false) ∧
    Same q i (q.after x (skip j false)) (q.deck (j+3) w) := by
  have a : Same (panel repeatOne) i x (install repeatOne j (false::w)) := h
  constructor
  · rw [Event,a.hardware.1,if_neg (by decide : ¬false=true)]
    exact ⟨j,false,skip j false,0,a.pop l (q.zero j w),by simp [Panel.Extend],rfl⟩
  have u := h.later (skip j false)
  rwa [q.advance] at u

theorem pass (a : Nat) (w : Word)
    (h : Same q i x (q.deck j (zeros a++w))) (l : j+3*a≤i) :
    ∃ t, Travel repeatOne x a t ∧
      Same q i (q.after x t) (q.deck (j+3*a) w) ∧
      launch j (zeros a++w)+t=launch (j+3*a) w := by
  induction a generalizing x j with
  | zero => exact ⟨0,.start,by simpa [Panel.origin,zeros] using h,by simp [zeros]⟩
  | succ a ih =>
    have e : zeros (a+1)++w=false::(zeros a++w) := by rw [zeros,List.replicate_succ];rfl
    rw [e] at h ⊢
    obtain ⟨c,g⟩ := zero _ h (by omega)
    have d := pop j false (zeros a++w)
    obtain ⟨t,p,s,u⟩ := ih g (by omega)
    rw [show j+3*(a+1)=j+3+3*a by omega]
    exact ⟨_,.next c p,by rw [q.plus];exact s,by rw [←Nat.add_assoc,d,u]⟩

def out (v : Bool) : Word := if v then [true] else []

theorem picked (b : Nat) (v : Bool)
    (h : Same q i x (q.deck j (v::zeros b))) (l : j+3*(b+1)+2≤i) :
    ∃ t, Travel repeatOne x (b+1) t ∧
      Same q i (q.after x t) (q.deck (j+3*(b+1)) (out v)) ∧
      launch j (v::zeros b)+t=launch (j+3*(b+1)) (out v) := by
  have e : limit (j+3) (zeros b)+2≤i := by
    unfold limit zeros
    rw [List.length_replicate]
    omega
  obtain ⟨f,g⟩ := Same.command (p:=repeatOne) (j:=j) (b:=v) (w:=zeros b) h e
  have z := (crossed repeatOne j v (zeros b)).2
  rw [show production repeatOne j v=out v by rfl] at g z
  obtain ⟨u,w,y,a⟩ := pass b (out v) g (by omega)
  rw [show j+3*(b+1)=j+3+3*b by omega]
  exact ⟨_,.next f w,by rw [q.plus];exact y,by rw [←Nat.add_assoc,z,a]⟩


theorem consume (a b : Nat) (v : Bool)
    (h : Same q i x (q.deck 0 (tape a b v))) (l : slot a b 0+2≤i) :
    ∃ t, Travel repeatOne x (a+b+1) t ∧
      Same q i (q.after x t) (q.deck (slot a b 0) (out v)) ∧
      launch 0 (tape a b v)+t=launch (slot a b 0) (out v) := by
  unfold slot at l
  obtain ⟨s,m,f,e⟩ := pass a (v::zeros b) h (by omega)
  obtain ⟨t,n,g,z⟩ := picked b v f (by omega)
  rw [show slot a b 0=0+3*a+3*(b+1) by unfold slot;omega,
    show a+b+1=a+(b+1) by omega]
  exact ⟨_,m.join n,by rw [q.plus];exact g,by rw [tape,←Nat.add_assoc,e,z]⟩

theorem again (r : Nat) (h : Same q i x (q.deck j [true])) (l : j+3*r+2≤i) :
    ∃ t, Travel repeatOne x r t ∧
      Same q i (q.after x t) (q.deck (j+3*r) [true]) ∧
      launch j [true]+t=launch (j+3*r) [true] := by
  induction r generalizing x j with
  | zero => exact ⟨0,.start,by simpa [Panel.origin] using h,by simp⟩
  | succ r ih =>
    obtain ⟨f,g⟩ := Same.command (p:=repeatOne) (j:=j) (b:=true) (w:=[]) h
      (by simp only [limit,List.length_nil];omega)
    have z := (crossed repeatOne j true []).2
    change Same q i _ (q.deck (j+3) [true]) at g
    change _=launch (j+3) [true] at z
    obtain ⟨u,c,m,d⟩ := ih g (by omega)
    rw [show j+3*(r+1)=j+3+3*r by omega]
    exact ⟨_,.next f c,by rw [q.plus];exact m,by rw [←Nat.add_assoc,z,d]⟩

def localBoard (a b r : Nat) (v : Bool) :=
  view repeatOne (tape a b v) (k a b r) (capture a b r)

theorem available (a b r : Nat) (v : Bool) :
    Same q (k a b r) (localBoard a b r v) (q.deck 0 (tape a b v)) := opened repeatOne _ _ _

theorem loop (a b r : Nat) :
    let x := localBoard a b r true
    let j := slot a b r
    ∃ t, Travel repeatOne x (a+b+1+r) t ∧
      Same q (j+2) (q.after x t) (q.deck j [true]) ∧
      launch 0 (tape a b true)+t=launch j [true] := by
  obtain ⟨s,m,h,e⟩ := consume a b true (available a b r true) (by unfold k slot;omega)
  obtain ⟨t,n,g,z⟩ := again (j:=slot a b 0) r h (by unfold k slot;omega)
  dsimp only
  have d : slot a b 0+3*r=slot a b r := by unfold slot;omega
  rw [d] at g z
  exact ⟨_,m.join n,by rw [q.plus];exact g,by rw [←Nat.add_assoc,e,show out true=[true] by rfl,z]⟩

theorem empties (a b r : Nat) :
    let x := localBoard a b r false
    let j := slot a b 0
    ∃ t, Travel repeatOne x (a+b+1) t ∧
      Event repeatOne.size (data repeatOne).length (q.after x t) true (skip j false) ∧
      launch 0 (tape a b false)+t=launch j [] := by
  have l : slot a b 0+2≤k a b r := by unfold k slot;omega
  obtain ⟨s,m,h,e⟩ := consume a b false (available a b r false) l
  exact ⟨s,m,Same.finish (p:=repeatOne) h l,e⟩

end Choice
end Rule30.Rotor.Front.Pair.Compass.Queue.Station
