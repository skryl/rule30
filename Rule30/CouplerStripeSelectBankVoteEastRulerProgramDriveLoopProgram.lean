import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveLoopStep

/-! Compile a free choice of four instructions. All twelve
opcode bits are parameters. The input does not depend on the
runtime or on any result of running the program. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Program := Fin 4 → Op

def phase (m : Nat) : Fin 4 := ⟨m%4,by omega⟩

def bits (p : Program) (j : Nat) :=
  let a := p (phase (j/3))
  if j%3=0 then a.v else if j%3=1 then a.w else a.z

def collect (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (b 0).toNat+2*collect (fun i => b (i+1)) n

theorem small (b : Nat → Bool) (n : Nat) : collect b n<2^n := by
  induction n generalizing b with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.pow_succ]
    have := ih (fun i => b (i+1))
    cases b 0 <;> simp <;> omega

theorem here (b : Nat → Bool) (n j : Nat) (l : j<n) :
    (collect b n).testBit j=b j := by
  induction n generalizing b j with
  | zero => omega
  | succ n ih =>
    rw [collect]
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases b 0 <;> simp <;> omega
    | succ j =>
      rw [Nat.testBit_succ]
      have e (a : Bool) (x : Nat) : (a.toNat+2*x)/2=x := by
        cases a <;> simp <;> omega
      rw [e]
      exact ih _ _ (Nat.lt_of_succ_lt_succ l)

def page (p : Program) : Page :=
  ⟨collect (fun j => bits p (j+8)) 4,small _ 4⟩

def lane (p : Program) : Lane := ⟨collect (bits p) 8,small _ 8⟩

theorem select (p : Program) (j : Nat) (l : j<12) :
    bit (page p) (lane p) j=bits p j := by
  by_cases e : j<8
  · rw [bit,if_pos e]
    exact here (bits p) 8 j e
  rw [bit,if_neg e]
  have v := here (fun i => bits p (i+8)) 4 (j-8) (by omega)
  dsimp only at v
  rw [show j-8+8=j by omega] at v
  exact v

theorem choice (p : Program) (m : Nat) :
    get (page p) (lane p) (phase m).val=p (phase m) := by
  let i := phase m
  have l : i.val<4 := i.isLt
  change get _ _ i.val=p i
  rw [get,select p _ (by omega),select p _ (by omega),select p _ (by omega)]
  have a : phase (3*i.val/3)=i := by apply Fin.ext;unfold phase;dsimp;omega
  have b : phase ((3*i.val+1)/3)=i := by apply Fin.ext;unfold phase;dsimp;omega
  have c : phase ((3*i.val+2)/3)=i := by apply Fin.ext;unfold phase;dsimp;omega
  simp only [bits,a,b,c,show 3*i.val%3=0 by omega,show (3*i.val+1)%3=1 by omega,
    show (3*i.val+2)%3=2 by omega]
  rfl

def frame (p : Program) (m : Nat) (f g : Bool) := seed (page p) (lane p) m f g

theorem same (h : Page) (i : Lane) {k j : Nat} (b : k%4=j%4) (f g : Bool) :
    seed h i k f g=seed h i j f g := by simp only [seed,head,b]

theorem transfer (p : Program) (m : Nat) (f g : Bool) :
    let y := (p (phase m)).act f g
    walk (frame p m f g) 16=frame p (m+1) y.1 y.2 := by
  have e := step (page p) (lane p) (phase m) f g
  dsimp only at e
  rw [choice,same _ _ (show (phase m).val%4=m%4 by unfold phase;dsimp;omega),
    same _ _ (show ((phase m).val+1)%4=(m+1)%4 by unfold phase;dsimp;omega)] at e
  exact e

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Loop
