import Rule30.DoubleRelayDriftLocate

/-!
One row-only reader covers every active instruction in both loops.
The same finite search budget suffices through the final division
test. No reference to the time of the switch appears in the reader.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
open Ruler
open Contact (distance)

def label : Balance.PC → PC
  | .first => .first
  | .second => .second
  | .last => .last
  | .spin => .spin
  | .halt => .halt

def initialRead (x : Row) (k : Nat) : Config PC :=
  let c := Split.inspect x k
  ⟨label c.pc,c.x,c.y⟩

def shifted (x : Row) (q : Nat) := fun j => center x q (j+2)

def inspect (x : Row) (k : Nat) : Config PC :=
  if x (-36) then
    let q := locate x k
    if center x q 4 then test (distance (center x q) k/512) q
    else if center x q 2 then bump (distance (shifted x q) k/512) q
    else initialRead x k
  else initialRead x k

variable {x : Row} {q r y k : Nat}

theorem Flow.right (h : Flow x r q) (ok : 512*r≤k) :
    distance (center x q) k=512*r := by
  apply Contact.find _ _ ok
  · rw [show 20+↑(512*r:Nat)=Split.line r by unfold Split.line;omega,h.front.one]
  intro i hi
  exact h.blank _ (by omega) (by unfold Split.line;omega)

theorem Flow.shifted (h : Flow x (r+1) q) (ok : 512*(r+1)≤k) :
    distance (Drift.shifted (run x 2) q) k=512*r+508 := by
  have g := h.front.many 2 (by unfold Split.line;omega)
  apply Contact.find (e:=by omega)
  · have e := g.one
    rw [along] at e
    rw [Drift.shifted,center,show 20+↑(512*r+508:Nat)+2+↑(span q)=
      Split.line (r+1)-2*↑(2:Nat)+↑(2:Nat)+↑(span q) by unfold Split.line;omega]
    exact e
  intro i hi
  have e := g.blank (20+i) (by omega) (by unfold Split.line;omega)
  rw [along] at e
  exact e

theorem Flow.phase (h : Flow x r q) :
    center x q 4=true ∧ center (run x 2) q 4=false ∧ center (run x 2) q 2=true := by
  have g (i : Int) (lo : 0≤i) (hi : i≤6) :
      center x q i=(word (turn q) (low (base q)) (high (base q))).testBit (i+2).toNat := by
    rw [h.prefix _ (by unfold Split.line;omega),(clock q).1 _ (by omega)]
  have a (j : Int) : center (run x 2) q j=run (center x q) 2 j := by
    have e := along x 2 q (j-2)
    rw [frame,show j-2+↑(2:Nat)=j by omega] at e
    exact e.symm
  rw [a,a]
  change center x q 4=true ∧
    localRule (localRule (center x q 2) (center x q 3) (center x q 4))
      (localRule (center x q 3) (center x q 4) (center x q 5))
      (localRule (center x q 4) (center x q 5) (center x q 6))=false ∧
    localRule (localRule (center x q 0) (center x q 1) (center x q 2))
      (localRule (center x q 1) (center x q 2) (center x q 3))
      (localRule (center x q 2) (center x q 3) (center x q 4))=true
  rw [g 0 (by decide) (by decide),g 1 (by decide) (by decide),g 2 (by decide) (by decide),
      g 3 (by decide) (by decide),g 4 (by decide) (by decide),
      g 5 (by decide) (by decide),g 6 (by decide) (by decide)]
  cases turn q <;> cases low (base q) <;> cases high (base q) <;> decide

theorem Flow.read (h : Flow x r q) (a : 512*r≤k) (b : q≤k) :
    inspect x k=test r q := by
  have w : x (-36)=true := h.indicator 0 (by decide)
  have u : Drift.locate x k=q := h.locate 0 (by decide) b
  simp only [inspect,w,if_true,u,h.phase.1,h.right a,show 512*r/512=r by omega]

theorem Flow.inc (h : Flow x (r+1) q) (a : 512*(r+1)≤k) (b : q≤k) :
    inspect (run x 2) k=bump r q := by
  simp only [inspect,h.indicator 2 (by decide),if_true,h.locate 2 (by decide) b,
    h.phase.2.1,Bool.false_eq_true,if_false,h.phase.2.2,h.shifted a,show (512*r+508)/512=r by omega]

theorem readBoth (h : Split.Ready x r y) (a : 512*r≤k) (b : 512*y+1≤k) :
    inspect x k=start r y ∧ inspect (run x 1) k=branch r y := by
  have g : initialRead x k=start r y ∧ initialRead (run x 1) k=branch r y := by
    rw [initialRead,initialRead,(h.read a b).1,(h.read a b).2]
    cases r <;> exact ⟨rfl,rfl⟩
  cases y with
  | succ y =>
    have w : x (-36)=false := before h 0 (by decide)
    simpa only [inspect,w,before h 1 (by decide),Bool.false_eq_true,if_false] using g
  | zero =>
    have v := fromZero h
    refine ⟨v.read a (by omega),?_⟩
    have u : center (run x 1) 0 4=false ∧ center (run x 1) 0 2=false := by
      change run x 1 4=false ∧ run x 1 2=false
      rw [v.same 1 (by decide) 4 (by decide),v.same 1 (by decide) 2 (by decide)]
      exact ⟨rfl,rfl⟩
    simp only [inspect,v.indicator 1 (by decide),if_true,v.locate 1 (by decide) (by omega : 0≤k),
      u.1,u.2,Bool.false_eq_true,if_false,g.2]

theorem observed (r y i k : Nat) (a : i≤r) (b : i≤y) (u : 512*r≤k) (v : 512*y+1≤k) :
    inspect (run (Split.seed r y) (512*i)) k=start (r-i) (y-i) ∧
    inspect (run (Split.seed r y) (512*i+1)) k=branch (r-i) (y-i) := by
  rw [run_add]
  exact readBoth (Split.live r y i a b) (by omega) (by omega)

theorem transfer (r y n k : Nat) (ok : y+n≤r) (u : 512*r≤k) :
    let z := run (Split.seed r y) (512*y+span n)
    inspect z k=test (r-y-n) n ∧
    (y+n<r → turn n=true → inspect (run z 2) k=bump (r-y-n-1) n) := by
  have h := live r y n ok
  refine ⟨h.read (by omega) (by omega),?_⟩
  intro p _
  rw [show r-y-n=r-y-n-1+1 by omega] at h
  exact h.inc (by omega) (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Drift
