import Rule30.BobbinRelayCounterCompactAlarm

/-! The optimized program still carries the live physical test. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
open Two
open Two.Paths (Atom history)
open Two.Ray (Table Label State)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Loaded)
set_option Elab.async false

variable {m j h : Nat}

def tail (p : Table m) (q : Label m) (v : Atom m → Bool) (j : Nat) :=
  (intake :: apply p q v j) ++ [release]
def start (p : Table m) (q : Label m) (j : Nat) := period*clock p q j + period
def contact (p : Table m) (q : Label m) (j : Nat) := start p q j + 59462
def after (p : Table m) (q : Label m) (j : Nat) :=
  10075 + period*(tail p q (fun _=>false) j).length
def override (x : Row) (p : Table m) (q : Label m) (j : Nat) (b : Bool) :=
  Pages.Switch.switch (run x (start p q j)) b

theorem sync (p : Table m) (q : Label m) (j : Nat) :
    contact p q j+(after p q j+965)=date p q j := by
  rw [contact,start,after,date,anchor,elapsed p q (fun _=>false)]
  simp only [period,work,tail,List.length_cons,List.length_append,List.length_nil]
  omega

theorem available (p : Table m) (s : State m) (l : j≤h) :
    ∃c,Cycle (run (board p s h) (start p s.pc j)) (Pages.store (before p s j).bit false)
      Pages.swap (Serial.tape (tail p s.pc (readout p s) j++c)) := by
  obtain ⟨u,r⟩ := spare p s.pc (readout p s) (Nat.succ_le_succ l)
  have g := loaded p s h
  rw [program,r,stages,List.append_assoc] at g
  have z := g.split
  rw [orbit,timing,done] at z
  have a : Loaded (run (board p s h) (period*clock p s.pc j))
      (reset :: Pages.swap :: (tail p s.pc (readout p s) j++u)) (mark (before p s j)) := z
  have e := a.advance
  rw [prime,←run_add] at e
  exact ⟨u,e⟩

theorem physical (p : Table m) (s : State m) (l : j≤h) :
    run (board p s h) (contact p s.pc j) 4653=(!(before p s j).bit) := by
  obtain ⟨_,g⟩ := available p s l
  rw [contact,run_add]
  exact Pages.Switch.raw g

theorem oneSite (p : Table m) (s : State m) (l : j≤h) (i : Int) :
    override (board p s h) p s.pc j (!(before p s j).bit) i ≠
      run (board p s h) (contact p s.pc j) i ↔ i=4653 := by
  obtain ⟨_,g⟩ := available p s l
  rw [contact,run_add]
  exact Pages.Switch.change g i

theorem redirected (p : Table m) (s t : State m) (q : s.pc=t.pc)
    (same : history p s j=history p t j) (f : LastFree p t j) (l : j+1≤h) :
    detector.fires (run (override (board p s h) p s.pc (j+1) (before p t (j+1)).bit)
      (after p s.pc (j+1)+965)) ↔ stopped p (iterateSource (Two.step p) t (j+1)) := by
  obtain ⟨u,g⟩ := available p s l
  have z : Loaded (run (override (board p s h) p s.pc (j+1) (before p t (j+1)).bit) 10075)
      (tail p s.pc (readout p s) (j+1)++u) (Pages.store (!(before p t (j+1)).bit) false) :=
    Pages.Switch.resume g _
  have w := z.split
  rw [orbit,←run_add] at w
  simp only [tail,join,eval,enter,effect,replacement p s t q same f,answer,
    List.length_append,List.length_cons,apply_length p s.pc (readout p s) (fun _=>false)] at w
  rw [run_add,after,tail,List.length_append,List.length_cons,List.length_cons,immediate w,marked,actual_bell]

end Rule30.ForwardLoom.Bobbin.Relay.Counter.Compact
