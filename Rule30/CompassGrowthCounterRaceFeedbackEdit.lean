import Rule30.CompassGrowthCounterRaceFeedbackCode

/-!
Two single-site interventions at the second contact. Check all
right extensions, retaining a shrinking window from -22+t to 9.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Queue.Flare (lit)
open Center.Reverse (word short crop tail)

def frameSet (ctrl : Bool) : Nat → List Nat
  | 0 => if ctrl then [0xa8074215]
    else [0xa4074215]
  | 1 => if ctrl then [0x5604b39a]
    else [0x5f04b39a]
  | 2 => if ctrl then [0x2987ce75]
    else [0x20c7ce75]
  | 3 => if ctrl then [0x176439ca]
    else [0x18b439ca]
  | 4 => if ctrl then [0x89f273d]
    else [0x6cb273d]
  | 5 => if ctrl then [0x6f0fce2]
    else [0x53cfce2,0x13cfce2]
  | 6 => if ctrl then [0x10c839b]
    else [0x2e3839b,0x1e3839b,0x3e3839b]
  | 7 => if ctrl then [0x1cbe274,0xcbe274]
    else [0x11a6274,0x1a6274]
  | 8 => if ctrl then [0x3c1bcb,0xbc1bcb]
    else [0xd5dbcb,0x15dbcb,0x95dbcb]
  | 9 => if ctrl then [0x23143c,0x63143c,0x43143c]
    else [0x2a243c,0x1a243c,0x5a243c,0x7a243c]
  | 10 => if ctrl then [0x3adb23,0x1adb23,0x32db23]
    else [0x35bf23,0x15bf23,0x25bf23,0x5bf23]
  | 11 => if ctrl then [0x524fa,0x1524fa,0xf24fa]
    else [0xa40fa,0x1a40fa,0x1e40fa,0x640fa,0x1640fa]
  | 12 => if ctrl then [0x6ff85,0xeff85,0xaff85,0x8ff85,0xff85]
    else [0xdf085,0x5f085,0x1f085,0x9f085]
  | 13 => if ctrl then [0x50066,0x10066,0x68066,0x8066,0x48066]
    else [0x20ce6,0x60ce6,0x10ce6,0x50ce6,0x70ce6]
  | 14 => if ctrl then [0x2c05d,0x1c05d,0x3c05d,0x1605d,0xe05d,0x2e05d,0x3e05d]
    else [0x38b9d,0x18b9d,0x1cb9d,0x3cb9d,0x2cb9d,0xcb9d]
  | 15 => if ctrl then [0x13062,0x3062,0x19862,0x9862,0x11862,0x1862]
    else [0x6c72,0x16c72,0x13c72,0x3c72,0xbc72,0x1bc72]
  | 16 => if ctrl then [0xec5b,0x2c5b,0xac5b,0x765b,0xf65b,0xd65b,0x165b,0x965b]
    else [0x534f,0xd34f,0x934f,0xe34f,0x234f,0xa34f,0xc34f,0x434f]
  | 17 => if ctrl then [0x1364,0x3364,0x7364,0x5364,0x49e4,0x9e4,0x29e4,0x19e4,0x59e4,0x79e4]
    else [0x6eb8,0x2eb8,0x7eb8,0x1ab8,0x3ab8,0x7ab8,0x5ab8,0x32b8,0x72b8]
  | 18 => if ctrl then [0x1e9f,0x3e9f,0x2e9f,0xe9f,0x3f1f,0xf1f,0x2f1f,0x371f,0x171f,0x271f,0x71f]
    else [0x1146,0x3146,0x146,0x1546,0x3546,0x2546,0x546,0x2f46,0xf46]
  | 19 => if ctrl then [0x1170,0x170,0x970,0x1970,0xd0,0x8d0,0x18d0,0x10d0,0x1cd0,0x4d0,0x14d0]
    else [0x1db5,0xdb5,0x1b5,0x11b5,0x1ab5,0xab5,0x1eb5,0x6b5,0x16b5,0x10b5,0x8b5,0x18b5]
  | _ => if ctrl then [0xd8c,0x18c,0x98c,0xf8c,0x78c,0xac,0x8ac,0xeac,0x6ac,0xcac,0x3ac,0x7ac,0xfac,0xbac]
    else [0x24a,0xa4a,0x14a,0x94a,0xd4a,0x54a,0xcca,0xeca,0x6ca]

def slide (n w : Nat) := (w ^^^ ((w/2) ||| (w/4)))%2^n

def on (k w : Nat) :=
  w.testBit (20-k)=false ∧ w.testBit (21-k)=false ∧
    w.testBit (22-k)=true ∧ w.testBit (23-k)=true

private theorem checkedMove (ctrl : Bool) (k : Fin 20) :
    ∀ w∈frameSet ctrl k.val,
      slide (31-k.val) w ∈ frameSet ctrl (k.val+1) ∧
      slide (31-k.val) (w+2^(32-k.val)) ∈ frameSet ctrl (k.val+1) := by
  cases ctrl <;> decide +revert +kernel

private theorem checkedLit (ctrl : Bool) (k : Fin 21) :
    ∀ w∈frameSet ctrl k.val,on k.val w ↔ ctrl=true ∧ (k.val=17 ∨ k.val=20) := by
  unfold on
  cases ctrl <;> decide +revert +kernel

theorem slide_word (z : Row) (i : Int) (n : Nat) :
    word (step z) (i+1) n=slide n (word z i (n+2)) := by
  rw [Center.Masks.word_next,slide,show 4=2*2 by decide,←Nat.div_div_eq_div_mul,
    Center.Reverse.tail,Center.driven,show (z i).toNat+2*word z (i+1) (n+1)=word z i (n+2) by rfl]

theorem extend (z : Row) (i : Int) (n : Nat) :
    word z i (n+1)=word z i n ∨ word z i (n+1)=word z i n+2^n := by
  have f := Nat.mod_add_div (word z i (n+1)) (2^n)
  rw [crop] at f
  have g : word z i (n+1)/2^n<2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,←Nat.pow_succ]
    exact short ..
  have small (m : Nat) (h : m<2) : m=0 ∨ m=1 := by omega
  rcases small _ g with e|e <;>
    rw [e] at f <;> omega

def Frame (ctrl : Bool) (z : Row) (k : Nat) :=
  word z (-22+↑k) (32-k)∈frameSet ctrl k

variable {ctrl : Bool} {z : Row} {k : Nat}

theorem Frame.tick (a : Frame ctrl z k) (h : k<20) : Frame ctrl (step z) (k+1) := by
  have q := checkedMove ctrl ⟨k,h⟩ _ a
  rw [Frame,show -22+↑(k+1:Nat)=(-22:Int)+↑k+1 by omega,show 32-(k+1)=31-k by omega,
    slide_word,show 31-k+2=32-k+1 by omega]
  rcases extend z (-22+↑k) (32-k) with e|e
  · rw [e];exact q.1
  rw [e];exact q.2

theorem Frame.travel (a : Frame ctrl z 0) (h : k≤20) : Frame ctrl (run z k) k := by
  induction k with
  | zero => exact a
  | succ k ih => exact (ih (by omega)).tick (by omega)

theorem Frame.hits (a : Frame ctrl z 0) (h : k≤20) :
    lit (run z k) ↔ ctrl=true ∧ (k=17 ∨ k=20) := by
  have e := checkedLit ctrl ⟨k,by omega⟩ _ (a.travel h)
  dsimp only [on] at e
  rw [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),
    show (-22:Int)+↑k+↑(20-k:Nat)= -2 by omega,show (-22:Int)+↑k+↑(21-k:Nat)= -1 by omega,
    show (-22:Int)+↑k+↑(22-k:Nat)=0 by omega,show (-22:Int)+↑k+↑(23-k:Nat)=1 by omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
