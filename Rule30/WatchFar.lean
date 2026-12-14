import Rule30.WatchIntervene

/-!
The number of earlier crossings and the remaining distance to the
test are independent. Every observed copy of the computed result
on this unbounded path controls the final decision.
-/
namespace Rule30.Watched.Control.Twelve.Cargo

open Store
open Gates (Op result)

variable {x : Nat} {g : Op} {a b : Bool}

theorem direct (p : present x g a b) (d : Nat) :
    alarm.eventually (runFrom d d x probe) ↔ phase (result g a b) d=true := by
  obtain ⟨u,v⟩ := arrived p d probe
  rw [v.eventual]
  cases e : phase (result g a b) d <;> rw [e] at u
  · exact iff_of_false (skip u.value) (by decide)
  exact iff_of_true ⟨_,(take u.value).1⟩ rfl

theorem decisive (p : present x g a b) (r k : Nat) :
    let d := r+k+1
    let s := runFrom d d x probe
    let z := run s (60+30*r)
    let i := (16:Int)+↑(12*k)
    z i=phase (result g a b) r ∧ (alarm.eventually (flip z i) ↔ ¬alarm.eventually s) := by
  have t := paired (odd p) (r+2) (k+1) (k+1) probe
  rw [show k+1+(r+2)=r+k+1+2 by omega,
    show r+2+(k+1)=r+k+1+2 by omega,show 30*(r+2)=60+30*r by omega] at t
  have e : Tag (after x (r+2)) (phase (result g a b) r) := (computed p).after r
  dsimp only
  rw [runFrom,t.eq,t.eventual,show (16:Int)+↑(12*k)=4+↑(12*(k+1)) by omega]
  exact reversal e k

theorem localGate (p : present x g a b) (d : Nat) (cs : List Nat) :
    let s := runFrom d d x cs
    let z := run s 30
    let u := z (19+↑(12*d)) || z (20+↑(12*d))
    u=result g a b ∧ run s (30*d+90) 2=phase u d := by
  have t := paired (odd p) 1 (d+1) (d+1) cs
  rw [show 1+(d+1)=d+2 by omega] at t
  have e := settles (odd p)
  have v := (computed p).value.symm.trans e.value
  obtain ⟨u,k⟩ := arrived p d cs
  dsimp only
  rw [k.eq,stored _ u,runFrom,t.eq,
    show (19:Int)+↑(12*d)=1+↑(12*(d+1)+6) by omega,
    show (20:Int)+↑(12*d)=1+↑(12*(d+1)+7) by omega,atSite,atSite]
  exact ⟨v.symm,congrArg (fun z => phase z d) v⟩

end Rule30.Watched.Control.Twelve.Cargo
