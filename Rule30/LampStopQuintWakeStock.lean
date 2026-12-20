import Rule30.LampStopQuintWakeBand

/-!
Follow the 60-site stock in the frame which moves thirty sites west
per ninety ticks. A finite check at the boundary plus a single check
on four periods covers the entire western half-line.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

/-- Bit zero is the leftmost site here, opposite to the ray numbering. -/
def tile : Nat := 0xfb864a183c74543
def add (w : Nat) := tile % 2^60 ||| (w <<< 60)
def attach (n w : Nat) : Band := ⟨60+(60+(60+n)),add (add (add w)),false⟩

def West (x : Row) (j : Int) :=
  ∀ k : Nat, Known x (j-60*(k+1)) 60 tile
def Patch (x : Row) (j : Int) (n w : Nat) := West x j ∧ Known x j n w

def check (n w m v : Nat) : Bool := accepts (roll (attach n w) 90) (60+m) (add v)

variable {x : Row} {j : Int} {n w m v : Nat}

theorem add_bits (w i : Nat) :
    (add w).testBit i = if i<60 then tile.testBit i else w.testBit (i-60) := by
  simp only [add,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases h : i<60
  · simp [h,show ¬i≥60 by omega]
  simp [h,show i≥60 by omega]

theorem attach_left (a : Known x j 60 tile) (b : Known x (j+60) n w) :
    Known x j (60+n) (add w) := by
  intro i l
  rw [add_bits]
  by_cases u : i<60
  · exact (a i u).trans (if_pos u).symm
  rw [if_neg u,show j+↑i=j+60+↑(i-60:Nat) by omega]
  exact b _ (by omega)

theorem split_left (a : Known x j (60+n) (add w)) :
    Known x j 60 tile ∧ Known x (j+60) n w := by
  constructor
  · intro i l
    rw [a i (by omega),add_bits,if_pos l]
  intro i l
  rw [show j+60+↑i=j+↑(60+i:Nat) by omega,a _ (by omega),add_bits,if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem West.before (h : West x j) (r : Nat) : West x (j-60*↑r) := by
  intro k
  rw [show j-60*↑r-60*(↑k+1)=j-60*(↑(k+r:Nat)+1) by omega]
  exact h _

theorem Patch.left (h : Patch x j n w) : Patch x (j-60) (60+n) (add w) := by
  refine ⟨by simpa using h.1.before 1,attach_left ?_ ?_⟩
  · simpa using h.1 0
  simpa using h.2

theorem Patch.fit (h : Patch x j n w) : Fits x (j-180) (attach n w) := by
  refine ⟨?_,by simp [attach]⟩
  rw [show j-180=j-60-60-60 by omega];exact h.left.left.left.2

theorem stable : accepts (roll (attach 60 tile) 90) 60 tile=true := by
  decide +kernel

theorem West.rest (h : West x j) (k : Nat) :
    Known (run x 90) (j-30-60*(↑(k+1:Nat)+1)) 60 tile := by
  have p : Patch x (j-60*(↑k+1)) 60 tile :=
    ⟨by simpa using h.before (k+1), h k⟩
  have z := recover p.fit stable
  rw [show j-60*(↑k+1)-180+↑(90:Nat)=j-30-60*(↑(k+1:Nat)+1) by omega] at z
  exact z

theorem Patch.move (h : Patch x j n w) (e : check n w m v=true) :
    Patch (run x 90) (j-30) m v := by
  obtain ⟨a,b⟩ := split_left (recover h.fit (t:=90) e)
  constructor
  · intro k
    cases k with
    | zero =>
      rw [show j-180+↑(90:Nat)=j-30-60*(↑(0:Nat)+1) by omega] at a
      exact a
    | succ k => exact h.1.rest k
  rw [show j-180+↑(90:Nat)+60=j-30 by omega] at b
  exact b

end Rule30.LampStop.Quint.Wake
