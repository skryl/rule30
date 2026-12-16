import Rule30.HiddenTileHollyApexEyeAlarm

/-! Replace only the three data bits at an arrival. A successful
receipt survives all further replacements of those three bits. -/
namespace Rule30.TagRelay.Apex.Eye
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Fir (view)

structure Input where
  a : Bool
  b : Bool
  c : Bool

def active (v : Input) := logic v.a v.b v.c
def edit (x : Row) (v : Input) : Row := fun j =>
  if j=116 then v.a else if j=117 then v.b else if j=118 then v.c else x j
def written (x : Row) (v : Input) := run (edit (run x 12112) v) 225

variable {x y : Row} {d : Bool}

theorem other (x : Row) (v : Input) (j : Int) (l : j<116 ∨ 118<j) :
    edit x v j=x j := by
  rw [edit,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

private theorem applyDock (h : Dock (view x 114) y d) (v : Input) :
    Ready (run (edit x v) 225) y (phase (d || active v)) := by
  let p := view (edit x v) 114
  have a : LeftEq p (target y) := by
    intro j l
    rw [show p j=edit x v (114+j) from rfl,other _ _ _ (by omega)]
    exact h.1 _ l
  have z : Has p 0 5 (packet v.a v.b v.c+d.toNat) := by
    have u : ∀r b c e : Bool,
        let q := packet b c e+r.toNat
        q.testBit 0=r ∧ q.testBit 1=true ∧ q.testBit 2=b ∧ q.testBit 3=c ∧ q.testBit 4=e :=
      by decide
    obtain ⟨f,s,t,w,l⟩ := u d v.a v.b v.c
    intro k b
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · rw [f]
      cases d
      · exact (show Has (view x 114) 0 2 2 from h.2) 0 (by decide)
      exact (show Has (view x 114) 0 5 23 from h.2) 0 (by decide)
    · rw [s]
      cases d
      · exact (show Has (view x 114) 0 2 2 from h.2) 1 (by decide)
      exact (show Has (view x 114) 0 5 23 from h.2) 1 (by decide)
    · exact t
    · exact w
    exact l
  have u : ∃c,Valid (packet v.a v.b v.c+d.toNat) (d || active v) c := by
    cases d
    · exact checked _ _ _
    exact any _ _ _
  obtain ⟨c,b,w⟩ := u
  have r := Direct.transmit (t:=225) (w:=339) (z:=patch) (c:=edges)
      (width:=5) (input:=packet v.a v.b v.c+d.toNat)
      (extent:=HiddenTile.Holly.Home.Sixteen.span (phase (d || active v)))
      (output:=HiddenTile.Holly.Home.Sixteen.code (phase (d || active v))) ⟨a,z⟩ b w
  have e : view (run p 225) (↑(225:Nat)-↑(339:Nat))=run (edit x v) 225 := by
    funext j
    rw [show p=view (edit x v) 114 from rfl,Fir.view_run,view,view]
    congr 1;omega
  rwa [e] at r

theorem accept (g : Ready x (issue y) (phase d)) (v : Input) :
    Ready (written x v) y (phase (d || active v)) := applyDock (x:=run x 12112) (docked g) v

theorem stays (g : Armed x true) (v : Nat → Input) (k : Nat) :
    Armed (Nat.rec x (fun i y => written y (v i)) k) true := by
  induction k with
  | zero => exact g
  | succ k ih => exact accept ih.ready (v k)

end Rule30.TagRelay.Apex.Eye
