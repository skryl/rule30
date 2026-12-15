import Rule30.CompassBellApertureSevenRead

/-!
Read the generated site 17. Two controls differ only on their last
pulse. The test covers all original inputs, a diagnostic change of
the generated site, and all upper suffixes.
-/
namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

def code53 (invert : Bool) := if invert then 0x1fbfbffe177d45 else 0x0fbfbffe177d45
def turns (invert : Bool) := (List.range 53).map (fun i => (code53 invert).testBit i)
def terminal := shove alternating false
def selector (invert : Bool) := FeedRail.rewind (turns invert) terminal

def toggled (edit : Bool) (x : Nat) := if edit then x ^^^ 2^16 else x
def sampleWord (a b e : Bool) := toggled e (wordAt a b)%2^widthAt a b
def outcome (a b e inv : Bool) := ((a ^^ b) ^^ e) ^^ inv

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

theorem certified : ∀ a b e inv : Bool,
    Motion.check 1 1 (· == (outcome a b e inv).toNat) (Motion.pulses 53 (code53 inv))
      ⟨widthAt a b,[sampleWord a b e]⟩=true := by decide +kernel

theorem travelBits {cs : List Bool} {x : Nat} (r : Rail)
    (h : Motion.legal (cs.map Motion.Op.pulse) x=true) :
    Gap (build (FeedRail.rewind cs r) x) cs.length
      (build r (Motion.result (cs.map Motion.Op.pulse) x)) := by
  induction cs generalizing x with
  | nil => exact Gap.refl _
  | cons b cs ih =>
    rw [List.map_cons,Motion.legal,Bool.and_eq_true] at h
    have e : b=false → x.testBit 0=false := by
      intro a;simpa [Motion.Op.ok,a] using h.1
    rw [FeedRail.rewind,List.length_cons,Nat.add_comm,List.map_cons,Motion.result]
    exact (Gap.single _ _ _ e).trans (ih h.2)

theorem routes {x : Nat} (a b e inv : Bool) (h : x%2^widthAt a b=sampleWord a b e) :
    ∃ z, z.testBit 0=outcome a b e inv ∧ Gap (build (selector inv) x) 53 (build terminal z) := by
  obtain ⟨l,v⟩ := Motion.sound (x:=x) (p:=⟨widthAt a b,[sampleWord a b e]⟩)
    (List.mem_singleton.mpr h) (certified a b e inv)
  have f : (turns inv).map Motion.Op.pulse=Motion.pulses 53 (code53 inv) := by
    simp [turns,Motion.pulses,Function.comp_def]
  rw [←f] at l v
  have u := Match.same (n:=1) (beq_iff_eq.mp v) 0 (by decide)
  rw [show (outcome a b e inv).toNat.testBit 0=outcome a b e inv by
    cases outcome a b e inv <;> rfl] at u
  have z := travelBits terminal l
  rw [show (turns inv).length=53 by simp [turns]] at z
  exact ⟨_,u,z⟩

end Rule30.Watched.Control.Seven.Edge
