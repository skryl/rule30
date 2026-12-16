import Rule30.CompassBellApertureSevenSoundPortRivetLedgerCounts

/-! The physical high can be the current writer or a veto of the
current writer. In the corresponding source comparison, at that
command the selected head alone changes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Flare.Focus
open Latch
open Pilot.Twins (program bead)

def Writes (w : Data) (i : Nat) (b : Bool) (tail : Data) :=
  (Path.state program w i).tape=b::tail ∧
  (Path.state program w (i+1)).tape=tail++(if b then bead else [])

theorem write (a v : Data) (b : Bool) (l : a.length%12=6) :
    Writes (a++b::v) a.length b (v++Scan.emitted program 0 a) := by
  have h := Scan.reached program 0 a (b::v)
  rw [Scan.start,List.cons_append] at h
  have q : production program (limit 0 a) b=(if b then bead else []) := by
    have g : Queue.phase program (limit 0 a)=⟨6,by decide⟩ := by
      apply Fin.ext
      change (0+3*a.length)/3%12=6
      omega
    cases b
    · rfl
    rw [production,g]
    rfl
  change Path.state program (a++b::v) a.length=_ at h
  rw [Writes,Path.successor,h,Scan.advance,q]
  exact ⟨rfl,rfl⟩

theorem joined (a v : Data) (d : Bool) :
    field (a++d::v)=(field a++pad)++d::List.replicate 5 false++field v := by
  unfold field
  rw [List.flatMap_append,List.flatMap_cons,unit]
  cases d <;> simp [pad,bead,List.append_assoc]

theorem sizeField (w : Data) : (field w).length=12*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    unfold field at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (unit d).length=12 by cases d <;> rfl]
    omega

theorem leftWriter (n : Nat) (a b v : Data) :
    ∃tail,∀d : Bool,
      let u:=a++d::b
      let j:=launch n (u.length+v.length) v.length
      Writes (source u v) (12*a.length+6) (run (compare n u v) (time a) (site j a)) tail := by
  let pre:=field a++pad
  let rest:=List.replicate 5 false++field b++divider++field v++finishSlot
  have l : pre.length=12*a.length+6 := by simp [pre,sizeField,pad]
  refine ⟨rest++Scan.emitted program 0 pre,fun d=>?_⟩
  have h := write pre rest d (by omega)
  rw [l] at h
  dsimp only
  rw [leftTap,show source (a++d::b) v=pre++d::rest by
    simp [source,joined,pre,rest,List.append_assoc]]
  exact h

theorem rightWriter (n : Nat) (u a b : Data) :
    ∃tail,∀d : Bool,
      let v:=a++d::b
      let j:=launch n (u.length+v.length) v.length
      Writes (source u v) (12*(u.length+1+a.length)+6)
        (!run (compare n u v) (time (inputs u a)) (site j (inputs u a))) tail := by
  let pre:=field u++divider++field a++pad
  let rest:=List.replicate 5 false++field b++finishSlot
  have l : pre.length=12*(u.length+1+a.length)+6 := by
    simp [pre,sizeField,pad,divider,Pilot.Twins.gap];omega
  refine ⟨rest++Scan.emitted program 0 pre,fun d=>?_⟩
  have h := write pre rest d (by omega)
  rw [l] at h
  dsimp only
  rw [rightTap,Bool.not_not,show source u (a++d::b)=pre++d::rest by
    simp [source,joined,pre,rest,List.append_assoc]]
  exact h

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
