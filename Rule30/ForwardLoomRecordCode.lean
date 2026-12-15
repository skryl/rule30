import Rule30.ForwardLoomRecordClock

/-! A finite encoding and an intervention at the actual moving
tap. The only two possible releases use exactly the same field
below that site. -/
namespace Rule30.ForwardLoom.Balance.Station
open Escort (adjust)
open Scale (detector)
open Weave (score edit)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (s : Station) (e : Nat)

def edited := edit (run (s.start e) s.ticks) (Scale.start s.tape)

theorem installed : Setup (run (s.start e) s.ticks) s.tape s.threshold := by
  rw [start,(s.restored _).1]
  exact ready ..

theorem tested : Setup (s.edited e) s.tape s.threshold := by
  let x := run (s.source e) s.ticks
  let y := edit x (Scale.start s.tape)
  have a : s.edited e=board y s.tape s.threshold := by
    rw [edited,start,(s.restored _).1]
    funext i
    by_cases b : i<Scale.pin s.tape
    · rw [edit,if_neg (by unfold Scale.pin at b;omega),below _ y _ _ b]
    rw [edit,above _ _ _ (by omega),above _ _ _ (by omega)]
    rfl
  rw [a]
  exact ready ..

theorem changed (i : Int) :
    s.edited e i≠run (s.start e) s.ticks i ↔ i=s.point := by
  unfold edited edit point Scale.pin
  split <;> simp_all

theorem value (b : Bool) :
    score s.tape b=s.reserve+score s.work (b==s.sense) := by
  rw [tape,(Escort.balance ..).1,Escort.Gate.program,Escort.adjust_score]

theorem heard : detector.eventually (s.start e) ↔ score s.work (s.answer e)≠s.limit := by
  have h : run (s.source e) s.ticks s.point=s.sample e := by
    rw [←s.contact e]
    exact ((s.restored _).2 s.ticks (by omega) s.point (by omega)).symm
  rw [start,event,h,s.value,threshold,Escort.Gate.answer]
  omega

theorem reversed : detector.eventually (s.edited e) ↔ score s.work (!(s.answer e))≠s.limit := by
  have g : s.edited e (Scale.pin s.tape)=(!s.sample e) := by
    rw [edited,edit,if_pos (show Scale.pin s.tape=Scale.start s.tape+957 from rfl),←s.contact e]
    rfl
  rw [(s.tested e).outcome g,s.value,threshold,Escort.Gate.answer,
    show ((!s.sample e)==s.sense)=(!(s.sample e==s.sense)) by
      cases s.sample e <;> cases s.sense <;> rfl]
  omega

def width (r : Int) := (r-s.shift-s.edge).toNat

theorem blank (r : Int) (h : Focus.origin s.ref r) (i : Int)
    (l : s.edge+↑(s.width r)≤i) : s.start e i=false := by
  have a : s.ref.tap (s.address+1)≤s.ref.d := by unfold Fast.Clock.tap;omega
  have z := h.1
  unfold width shift at l
  rw [s.initial e i (by omega)]
  exact Focus.blank _ r h _ _ (by unfold shift;omega)

def code (f : Word → Station) (r : Int) : Encoding where
  left := (Escort.Gate.code (fun a => (f a).toGate) (fun _ => r)).left
  right := Watched.code.right
  start a := (f a).edge
  data a := List.ofFn fun i : Fin ((f a).width r) =>
    (f a).start (launch 0 a) ((f a).edge+↑i.val)

theorem encoded (f : Word → Station) (r : Int) (w : Word)
    (a : Focus.origin (f w).ref r) :
    (code f r).row w=(f w).start (launch 0 w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    have b : Base ((f w).start (launch 0 w)) (f w).edge 47 := (f w).wall _
    rw [b _ h]
    simp only [Escort.Gate.code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f w).edge+↑(i-(f w).edge).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [blank _ _ _ a _ (by omega)]
  simp [Watched.code,Period.read]

end Rule30.ForwardLoom.Balance.Station
