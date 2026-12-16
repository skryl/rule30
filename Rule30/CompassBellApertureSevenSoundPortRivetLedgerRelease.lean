import Rule30.CompassBellApertureSevenSoundPortRivetLedgerSeparate
import Rule30.CompassBellApertureSevenSoundPortRivetLedgerRelay
import Rule30.CompassBellApertureSevenSoundPortRivetLedgerWrite

/-! The high tap in either half is a necessary command decision
on unit surplus. Compare ordinary executions with the opposite
head at that command, and separately clear only the reached tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger

variable {a b u v : Data}

theorem leftChoice (n : Nat) (l : (a++true::b).count true=v.count true+1) :
    let u:=a++true::b
    let q:=a++false::b
    let x:=compare n u v
    let p:=site (launch n (u.length+v.length) v.length) a
    let i:=12*a.length+6
    (∃tail,Writes (source u v) i true tail ∧ Writes (source q v) i false tail) ∧
    exhausts u v ∧ ¬exhausts q v ∧
    run x (time a) p=true ∧ Pin.Ring (run x) (due (u.length+v.length) v.length) n ∧
    Pin.Rest (Pin.change x p (time a)) := by
  obtain ⟨tail,g⟩ := leftWriter n a b v
  have h (d : Bool) : Writes (source (a++d::b) v) (12*a.length+6) d tail := by
    have r := g d
    dsimp only at r
    rwa [leftTap] at r
  refine ⟨⟨tail,h true,h false⟩,(halts _ _).mpr (by omega),?_,
    decisive n _ _ l a (b++invert v) (by simp [inputs,List.append_assoc])⟩
  rw [halts]
  simp [List.count_cons] at l ⊢
  omega

theorem rightChoice (n : Nat) (l : u.count true=(a++false::b).count true+1) :
    let v:=a++false::b
    let q:=a++true::b
    let x:=compare n u v
    let p:=site (launch n (u.length+v.length) v.length) (inputs u a)
    let i:=12*(u.length+1+a.length)+6
    (∃tail,Writes (source u v) i false tail ∧ Writes (source u q) i true tail) ∧
    exhausts u v ∧ ¬exhausts u q ∧
    run x (time (inputs u a)) p=true ∧ Pin.Ring (run x) (due (u.length+v.length) v.length) n ∧
    Pin.Rest (Pin.change x p (time (inputs u a))) := by
  obtain ⟨tail,g⟩ := rightWriter n u a b
  have h (d : Bool) : Writes (source u (a++d::b)) (12*(u.length+1+a.length)+6) d tail := by
    have r := g d
    dsimp only at r
    rwa [rightTap,Bool.not_not] at r
  refine ⟨⟨tail,h false,h true⟩,(halts _ _).mpr (by omega),?_,
    decisive n _ _ l (inputs u a) (invert b) (by simp [inputs,invert,List.append_assoc])⟩
  rw [halts]
  simp [List.count_cons] at l ⊢
  omega

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
