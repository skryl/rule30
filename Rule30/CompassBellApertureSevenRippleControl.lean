import Rule30.CompassBellApertureSevenRippleSource

namespace Rule30.Watched.Control.Seven.Edge.Ripple
open Twist (Command)
open Anchor (Configuration)

def Report (a : Configuration) (b y : Bool) :=
  ∃ j c,a.tape.length≤j ∧ Anchor.table.Clear a j c ∧
    Anchor.Fires 0 (Scan.binary b false) c ∧
    (Anchor.reports (Anchor.toggleAt b true c) ↔ y=true) ∧
    (y=false → Anchor.alive (Anchor.toggleAt b true c))

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

theorem joint (xs ys : List Command) (g : Command) :
    let cs := word xs ys
    let b := Twist.final xs false
    let r := base xs ys
    let a := Twist.next g (Twist.final ys b)
    let z := Twist.next g (Twist.final ys (!b))
    Result (Twist.initial cs g) a (Twist.startTime cs+6) ∧
    sample xs ys g (point xs ys)=b ∧
    Result (changed xs ys g) z (252+(due r ys+6)) ∧
    Twist.Trace r ys (!b) (run (changed xs ys g) 252) ∧
    (Anchor.reports (Twist.source cs g) ↔ a=true) ∧ Report (Twist.source cs g) b z := by
  let cs := word xs ys
  let b := Twist.final xs false
  have p := Twist.answer cs g
  have h := Twist.supported cs g
  have e : Twist.final cs false=Twist.final ys b := by
    unfold cs word
    rw [Twist.append,Twist.final]
    have m : Twist.next keep b=b := by cases b <;> rfl
    exact congrArg (Twist.final ys) m
  rw [e] at p
  obtain ⟨u,v,_,l,o⟩ := single xs ys g
  refine ⟨p,v,o,l.records,(Anchor.exact h).symm.trans (Anchor.answer p),?_⟩
  let i := 15*Twist.remaining (base xs ys) ys+74
  have t : (↑i:Int)=point xs ys := by unfold i point site;omega
  have y : i≤15*(Twist.blocks cs.length+4)+time xs := by
    simp only [i,Twist.remaining,base,Twist.blocks,cs,word,List.length_append,List.length_cons]
    omega
  have k := Anchor.replace h u (by unfold time;omega) (i:=i) (by unfold i;omega) y
  dsimp only at k
  have w : run (Twist.initial cs g) (time xs) i=b := by rw [t];exact v
  rw [w,t] at k
  obtain ⟨j,c,m,a,f,q,r⟩ := k
  have phase : Edge.phase (time xs)=Edge.phase 0 := Fin.ext (by
    simp only [Edge.phase,time,Twist.cost];omega)
  have d : ScanHead.address (time xs) (Scan.binary (!b) false)=
      ScanHead.address 0 (Scan.binary (!b) false) := by
    rw [ScanHead.address,ScanHead.address,ScanHead.symbol,ScanHead.symbol,phase]
  rw [d] at q r
  refine ⟨j,c,m,a,?_,q.trans (Anchor.answer o),?_⟩
  · simpa only [Anchor.Fires,ScanHead.address,ScanHead.symbol,phase] using f
  intro z
  rw [z] at o
  exact r o

def Transcript (c : Configuration) (cs : List Slot) (y : Bool) :=
  ∃ n a z,c.tape.length≤n ∧ Anchor.table.Clear c n a ∧ Anchor.Probes a (log cs false) z ∧
    (Anchor.reports z ↔ y=true) ∧ (y=false → Anchor.alive z)

theorem paired (cs : List Slot) (g : Command) :
    let r := Twist.rest cs.length
    let s := rowOf cs g
    let x := run s 56
    let y := Twist.next g (value cs false)
    (∀ i<56,¬alarm.fires (run s i)) ∧ Observed r cs false x ∧
    Result (play r cs x) y (Twist.duration r+6) ∧
    Transcript (Twist.source (code cs) g) cs y := by
  obtain ⟨u,p,v⟩ := runCopies cs g
  refine ⟨u,p,v,?_⟩
  have h := Twist.supported (code cs) g
  rw [rowOf,Twist.wired] at u p v
  obtain ⟨t,x,b,z,e⟩ := Anchor.timeline h 56 u
  have m := b.read (d:=55) (by decide) (by decide) 1 (by decide)
    (by unfold Anchor.width;omega)
  have a : (Anchor.input (Twist.initial (code cs) g) (Twist.size (code cs).length)
      (Twist.blocks (code cs).length+4)).length≤t 56 :=
    Nat.le_trans m.2.2.1 (Nat.le_of_lt m.2.1)
  obtain ⟨w,o,k⟩ := Anchor.Mirror.diagnostics cs false (z.current h)
    (by decide) (by decide) (by simp [Twist.blocks,code]) p
  refine ⟨_,_,_,a,e,o,k.exact.symm.trans (Anchor.answer v),?_⟩
  intro y
  rw [y] at v
  exact k.forever v

theorem parity (w : List Bool) :
    code (w.map Slot.probe)=List.replicate w.length keep ∧
    value (w.map Slot.probe) false=Twist.parity w := by
  constructor
  · induction w with
    | nil => rfl
    | cons b w ih =>
      simp only [List.map_cons,List.length_cons,List.replicate_succ]
      exact congrArg (List.cons keep) ih
  rw [value,List.map_map]
  exact Twist.folded w false

end Rule30.Watched.Control.Seven.Edge.Ripple
