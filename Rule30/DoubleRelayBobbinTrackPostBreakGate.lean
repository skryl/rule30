import Rule30.DoubleRelayBobbinTrackPostBreakStream
import Rule30.DoubleRelayBobbinTrackPostBeamLatch

/-! A running receiver with one fixed input pin. A request lowers
that pin on a half-period tick. An arbitrary sequence of requests
on low half-periods is ineffective. The first request on a high
half-period launches the front and all future requests are harmless. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Cable.Ferry (Held)
set_option Elab.async false

abbrev Requests := Nat → Bool

def contact (m : Int) (r : Requests) : Beam.Mask := fun t i =>
  decide (t%220=0 ∧ i=m-1 ∧ r t=true)

def station (m : Int) (r : Requests) := Beam.trial (stock m) (contact m r)

def Hit (r : Requests) := ∃j,r (440*j)=true

variable {m : Int} {r : Requests} {t s k : Nat}

theorem half (m : Int) (j : Nat) :
    run (stock m) (440*j)=stock m ∧ run (stock m) (440*j+220) (m-1)=false := by
  have p : run (stock m) (440*j)=stock m := by
    rw [show 440*j=11*(40*j) by omega,rides,shift (b:=m) (by omega)]
  refine ⟨p,?_⟩
  rw [run_add,p,show 220=11*20 by decide,rides,stock,
    show (m-3*↑(20:Nat)-2-(m-1))%120=59 by omega]
  decide +kernel

theorem west (m : Int) (r : Requests) : West (station m r) (m-1) := by
  intro t a u
  rw [station,Beam.trial,Beam.clear,contact,if_neg (by simp [show a≠m-1 by omega])]

theorem before (e : ∀j,440*j≤t → r (440*j)=false) (m : Int) :
    station m r t=run (stock m) t := by
  funext a
  apply Beam.keep (s:=t+(-a).toNat+1) (T:=t) _ (Nat.le_refl _) _ (by omega)
  intro v b i _ h
  obtain ⟨u,f,g⟩ := of_decide_eq_true h
  rcases (show v=440*(v/440) ∨ v=440*(v/440)+220 by omega) with z|z
  · have p := e (v/440) (by omega)
    rw [←z,g] at p
    contradiction
  rw [z,f]
  exact (half m _).2

theorem undisturbed (h : ¬Hit r) (m : Int) : station m r=run (stock m) :=
  funext fun _t => before (fun j _ => Bool.eq_false_iff.mpr (fun e => h ⟨j,e⟩)) m

theorem start (z : r (440*k)=true) (l : ∀j,j<k → r (440*j)=false) (m : Int) :
    Held (station m r (440*k)) m := by
  have g : station m r (440*k)=Beam.clear (contact m r) (440*k) (stock m) := by
    rw [←(half m k).1]
    cases e : 440*k with
    | zero => rfl
    | succ t =>
      have b := before (r:=r) (t:=t) (fun j u => l j (by omega)) m
      change Beam.trial (stock m) (contact m r) t=_ at b
      rw [station,Beam.trial,b,run]
  rw [g,arrive]
  constructor
  · intro i a
    rw [Beam.clear,contact,if_neg (by simp [show i≠m-1 by omega])]
  rw [Beam.clear,contact,if_pos (by simp [z,show (440*k)%220=0 by omega])]

theorem launched (z : r (440*k)=true) (l : ∀j,j<k → r (440*j)=false) (m : Int) :
    Held (station m r (440*k+11)) (m-3) := by
  have a : ∀j≤11,station m r (440*k+j)=run (station m r (440*k)) j := by
    intro j
    induction j with
    | zero => intro _;rfl
    | succ j ih =>
      intro b
      funext i
      rw [run,←ih (by omega),Nat.add_succ,station,Beam.trial,Beam.clear,contact,
        if_neg (by simp [show (440*k+j+1)%220≠0 by omega])]
  rw [a 11 (Nat.le_refl _)]
  exact (start z l m).forever 1 |>.1

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
