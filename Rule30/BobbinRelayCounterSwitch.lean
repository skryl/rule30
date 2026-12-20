import Rule30.BobbinRelayCounterAlternate
import Rule30.BobbinRelayPageSwitch

/-!
A physical re-read of the preceding branch. Each ordinary stage
exposes its bit at the same cell 4653. A diagnostic copy can set
that one cell and let the original remaining tape run unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter
open Two
open Two.Paths (Path Atom history)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook Loaded)
set_option Elab.async false

variable {m j h : Nat} {p : Table m} {s t : State m} {x : Row} {c : Codebook}

def tail (q : Label m) (v : Atom m → Bool) (j : Nat) : Codebook :=
  (intake :: scan q v (proposals q j)) ++ [release]
def start (q : Label m) (j : Nat) := period*clock q j + period
def contact (q : Label m) (j : Nat) := start q j + 59462
def after (q : Label m) (j : Nat) :=
  10075 + period*(tail q (fun _=>false) j).length
def override (x : Row) (q : Label m) (j : Nat) (b : Bool) :=
  Pages.Switch.switch (run x (start q j)) b

theorem tail_length (q : Label m) (v : Atom m → Bool) (j : Nat) :
    (tail q (fun _=>false) j).length=(tail q v j).length := by
  simp only [tail,List.length_append,List.length_cons,scan_length q v (fun _=>false)]

theorem sync (q : Label m) (j : Nat) : contact q j+(after q j+965)=date q j := by
  rw [contact,start,after,date,anchor,elapsed q (fun _=>false)]
  simp only [period,work,tail,List.length_cons,List.length_append,List.length_nil]
  omega

theorem spinning (p : Table m) (s : State m) (j : Nat)
    (g : Loaded x (stages s.pc (readout p s) (j+1)++c) (mark .low)) :
    Cycle (run x (start s.pc j)) (Pages.store (before p s j).bit false) Pages.swap
      (Serial.tape (tail s.pc (readout p s) j++c)) := by
  rw [stages,List.append_assoc] at g
  have u := g.split
  rw [orbit,timing,done] at u
  have a : Loaded (run x (period*clock s.pc j))
      (reset :: Pages.swap :: (tail s.pc (readout p s) j++c)) (mark (before p s j)) := u
  have e := a.advance
  rw [prime,←run_add] at e
  exact e

theorem available (p : Table m) (s : State m) (l : j≤h) :
    ∃c,Cycle (run (board p s h) (start s.pc j)) (Pages.store (before p s j).bit false)
      Pages.swap (Serial.tape (tail s.pc (readout p s) j++c)) := by
  obtain ⟨u,r⟩ := spare s.pc (readout p s) (Nat.succ_le_succ l)
  have g := loaded p s h
  rw [program,r] at g
  exact ⟨u,spinning p s j g⟩

theorem physical (p : Table m) (s : State m) (l : j≤h) :
    run (board p s h) (contact s.pc j) 4653=(!(before p s j).bit) := by
  obtain ⟨_,g⟩ := available p s l
  rw [contact,run_add]
  exact Pages.Switch.raw g

theorem ordinary (p : Table m) (s : State m) (l : j≤h) :
    override (board p s h) s.pc j (before p s j).bit=run (board p s h) (contact s.pc j) := by
  obtain ⟨_,g⟩ := available p s l
  rw [contact,run_add]
  exact Pages.Switch.identity g

theorem oneSite (p : Table m) (s : State m) (l : j≤h) (i : Int) :
    override (board p s h) s.pc j (!(before p s j).bit) i ≠
      run (board p s h) (contact s.pc j) i ↔ i=4653 := by
  obtain ⟨_,g⟩ := available p s l
  rw [contact,run_add]
  exact Pages.Switch.change g i

theorem resumed (p : Table m) (s : State m) (l : j≤h) (b : Bool) :
    ∃c,Loaded (run (override (board p s h) s.pc j b) (after s.pc j)) c
      (release (eval (scan s.pc (readout p s) (proposals s.pc j)) (ready b))) := by
  obtain ⟨u,g⟩ := available p s l
  have z : Loaded (run (override (board p s h) s.pc j b) 10075)
      (tail s.pc (readout p s) j++u) (Pages.store (!b) false) := Pages.Switch.resume g b
  have w := z.split
  rw [orbit,←run_add,←tail_length] at w
  simp only [tail,join,eval,enter] at w
  exact ⟨u,w⟩

theorem immediate {i : Value} (g : Loaded x c i) :
    detector.fires (run x 965) ↔ i=4 := by
  rw [g.spatial]
  constructor
  · rintro ⟨k,_,a,e⟩
    have z : k=0 := by unfold anchor period at a;omega
    subst k
    exact e
  exact fun e => ⟨0,Nat.zero_le _,rfl,e⟩

theorem redirected (p : Table m) (s t : State m) (q : s.pc=t.pc)
    (same : history p s j=history p t j) (f : LastFree p t j) (l : j+1≤h) :
    detector.fires (run (override (board p s h) s.pc (j+1) (before p t (j+1)).bit)
      (after s.pc (j+1)+965)) ↔ stopped p (iterateSource (Two.step p) t (j+1)) := by
  obtain ⟨_,g⟩ := resumed p s l (before p t (j+1)).bit
  rw [replacement p s t q same f,answer] at g
  rw [run_add,immediate g,marked,actual_bell]

end Rule30.ForwardLoom.Bobbin.Relay.Counter
