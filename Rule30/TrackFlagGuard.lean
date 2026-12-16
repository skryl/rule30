import Rule30.TrackFlagPulse

/-! The same full source and physical receiver under any odd admission
period. Only the final slot in each period can set the hardware latch. -/
namespace Rule30.TrackFlag.Fixed
open TrackBeacon (Word)
open ForwardLoom.B75
open TagRelay.Apex.Beacon.Long (test count)
open Schedule (on grant)
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

variable (p : Two.CM.Table) (s : Two.CM.State) (q : Nat) (b : Bool) (y : Word)

def circuit := scheduled q b (raw p s) y

def terminal := (circuit p s q b y).Stop DoubleRelay.Bobbin.Track.Twin.Fixed.P (packed p s)
def traffic := (circuit p s q b y).Supply DoubleRelay.Bobbin.Track.Twin.Fixed.P (packed p s)

theorem source :
    (∃t,terminal p s q b y t) ↔ Two.CM.Terminates p s := by
  rw [terminal,Mount.source]
  exact (DoubleRelay.Bobbin.Track.Twin.Fixed.correct (Two.CM.program p) (Two.CM.start p s)).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem total (dense : Bool) (d : Nat) :
    let x := (circuit p s q b y).x
    ((∃t,terminal p s q b y t) ↔ Two.CM.Terminates p s) ∧
    ((∃t≥d,test count dense x t) ↔
      ∃n,n%(2*q+1)=2*q ∧ run x (1048576*n+13577) 17=true) := by
  refine ⟨source p s q b y,?_⟩
  dsimp only
  rw [Schedule.detects (circuit p s q b y).armed]
  change (∃n,grant q (circuit p s q b y).x n=true) ↔ _
  simp only [grant,on,Schedule.period,Bool.and_eq_true,decide_eq_true_eq,Diagonal.data]

theorem supplied (dense : Bool) (d : Nat) {lag : Nat → Nat} (h : traffic p s q b y lag) :
    (∃t≥d,test count dense (circuit p s q b y).x t) ↔ Two.CM.Terminates p s :=
  (Mount.spotted h dense d).trans (source p s q b y)

theorem shared (m : Nat) (l : m≤2) :
    Diagonal.data (circuit p s q b y).x m=Diagonal.data (scheduled q b commonTape []).x m := by
  apply light_cone
  intro j _ h
  exact commonCell p s b y q j (by omega)

theorem idle {x : Row} {n : Nat} (g : grant q x n=true) : 2*q≤n := by
  rw [grant,on,Bool.and_eq_true,decide_eq_true_eq] at g
  exact g.1 ▸ Nat.mod_le n (Schedule.period q)

theorem guard (dense : Bool) {t : Nat} (l : t<1048576*(2*q+1)+15679) :
    ¬test count dense (circuit p s q b y).x t := by
  intro h
  obtain ⟨m,e,_,n,k,v⟩ := (Schedule.sensor (circuit p s q b y).armed dense t).mp h
  have z := idle q v
  omega

theorem selected (dense : Bool) :
    test count dense (circuit p s q b y).x (1048576*(2*q+1)+15679) ↔
      run (circuit p s q b y).x (1048576*(2*q)+13577) 17=true := by
  rw [Schedule.sensor (circuit p s q b y).armed]
  constructor
  · rintro ⟨m,e,_,n,k,v⟩
    have z := idle q v
    rw [show n=2*q by omega,grant,Bool.and_eq_true] at v
    exact v.2
  intro u
  refine ⟨2*q+1,rfl,by omega,2*q,by omega,?_⟩
  change grant q (circuit p s q b y).x (2*q)=true
  rw [grant,on,Schedule.period,Nat.mod_eq_of_lt (by omega)]
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true rfl,u⟩

/-- External finite observation of the first enabled turn in the
three-turn experiment. -/
def Third (b : Bool) := Diagonal.data (scheduled 1 b commonTape []).x 2=false

theorem guarded (h : Third b) (dense : Bool) {t : Nat} (l : t<7355711) :
    ¬test count dense (circuit p s 1 b y).x t := by
  intro u
  obtain ⟨m,e,k,n,w,v⟩ := (Schedule.sensor (circuit p s 1 b y).armed dense t).mp u
  change grant 1 (circuit p s 1 b y).x n=true at v
  rw [grant,on,Schedule.period,Bool.and_eq_true,decide_eq_true_eq] at v
  have f : n=2 := by omega
  subst n
  have a := (shared p s 1 b y 2 (by decide)).trans h
  exact Bool.false_ne_true (a.symm.trans v.2)

end Rule30.TrackFlag.Fixed
