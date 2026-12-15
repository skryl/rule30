import Rule30.CompassBellApertureSevenSpringProgram

namespace Rule30.Watched.Control.Seven.Edge.Spring
open FeedRail
open Twist (Command glyph half)
open Ripple (keep)

def Ready (p : Rail) (b : Bool) (s : Row) :=
  ∃ x,Onward x ∧ s=build p (half b x)

def replace (e : Bool) (s : Row) (i : Int) := if e then flip s i else s

def spend (s : Row) (e : Bool) :=
  shift 75 (run (replace e (run s 28) (-1)) 252)

variable {p : Rail} {s : Row} {b : Bool} {g : Command}

theorem Ready.read (h : Ready p b s) : s 3=b := by
  obtain ⟨x,u,rfl⟩ := h
  exact (Control.right _ _ 2).trans (Twist.phaseGap b u).2

theorem Ready.fields (h : Ready (Motion.compile (slot g) p) b s) :
    s (-8)=g.1 ∧ s (-2)=g.2 ∧ s 3=b := by
  refine ⟨?_,?_,h.read⟩ <;> obtain ⟨x,u,rfl⟩ := h
  · exact (Twist.labels g).1
  · exact (Twist.labels g).2

theorem Ready.play (h : Ready (Motion.compile (slot g) p) b s) :
    Ready p (Twist.next g b) (shift 75 (run s 280)) := by
  obtain ⟨x,u,rfl⟩ := h
  obtain ⟨y,w,v⟩ := step u p g b
  exact ⟨y,w,by rw [←moved,v.eq]⟩

set_option maxRecDepth 4096 in
theorem Ready.probe (h : Ready (Motion.compile (slot keep) p) b s) :
    run s 28 (-1)=b ∧ Ready p (!b) (spend s true) := by
  obtain ⟨x,u,rfl⟩ := h
  obtain ⟨z,q,v,y,w,d⟩ := Ripple.contact u b
  have f := Ripple.clocked (x:=row (train 3 (Twist.window keep b x))) p (fun _ l => left _ _ l) (wallStep v) (by decide) 252
  have a := prelude p (d:=0) (s:=row (extend (Ripple.invert z))) (fun _ l => left _ _ l) d.silent
  rw [d.eq,plugged p] at a
  constructor
  · let s := build (Motion.compile (slot keep) p) (half b x)
    change shift 75 (run s 28) (Ripple.site 0)=b
    unfold s
    rw [←moved,placed,f.eq,paste,if_neg (by unfold Ripple.site;omega),laid,shift]
    exact (right _ _ _).trans q
  refine ⟨y,w,?_⟩
  have m (r : Row) : shift 75 (flip r (-1))=flip (shift 75 r) (Ripple.site 0) := by
    funext i
    simp only [flip,shift,show i-↑(75:Nat) = -1 ↔ i=Ripple.site 0 by unfold Ripple.site;omega]
  simp only [spend,replace,if_true]
  rw [←moved,m,←moved,placed,f.eq,Ripple.changePlug,
    show extend z=train (0+1) z by rfl,Ripple.shifted]
  exact a.eq

theorem Ready.consume (h : Ready (Motion.compile (slot keep) p) b s) (e : Bool) :
    Ready p (b ^^ e) (spend s e) := by
  cases e with
  | false =>
    rw [Bool.xor_false,spend,replace,if_neg (by decide),←run_add]
    exact (show Twist.next keep b=b by cases b <;> rfl) ▸ h.play
  | true => simpa using h.probe.2

end Rule30.Watched.Control.Seven.Edge.Spring
