import Rule30.WatchDuet

/-!
A compiler to the three generators. Every map of the four states
needs at most eight elementary commands. Each 16-bit entry below
contains a word, two bits per command, least significant first.
All 1,024 outcomes are checked directly.
-/
namespace Rule30.Watched.Control.Motion.Duet

abbrev Map := State → State
abbrev Script := List OpCode

def eval : Script → State → State
  | [],i => i
  | o::os,i => eval os (act o i)

def unpack : Nat → Nat → Script
  | 0,_ => []
  | n+1,u => match u%4 with
    | 1 => .turn :: unpack n (u/4)
    | 2 => .cycle :: unpack n (u/4)
    | 3 => .merge :: unpack n (u/4)
    | _ => []

def row : Nat → Nat
  | 0 => 0xeeb6015e00ee03b701be1bae075e06f7003e07be03ae00f70edd1bdd03dd3db7
  | 1 => 0xd760095003503ba025a0076002b1d7a00da02b903750eba00ed075d03ad0f76
  | 2 => 0x257601b50016057a06da01db00796eba0169000702b61efa015d1bad07bd576d
  | 3 => 0x35db25790d79eeb9025706e5000106fa00d7000a00e500fa0eeb01bd003d0f6d
  | 4 => 0xef600050395003b001a01e502ba01d700d500ad037600eb03b91d790eb90f75
  | 5 => 0x2eb6002e00b700e902e907ae02b700ae02dd0add0db700dd000e01ee00370eb6
  | 6 => 0x176006b00ba025606b907751eba01da002d07ad0b6d01ed00a5007507ba1d76
  | 7 => 0x5db01792eb90ef9001706b60b95002502eb02d5036d000d00ef0056003a03e5
  | 8 => 0x16b61b950029005706d5076d001d06eb0002007a0ae501ef05796eb91ef915db
  | 9 => 0x2f606ba000b005a01ad077601eb01d500b91eb902db07b900150795007b1ef6
  | 10 => 0x17ae06b701ae06e91add1db701dd06dd0b5e00771eb6001e006e01b701e96eb6
  | 11 => 0xbdb5eba02f916b917ad1b6d0b5d006d002f2d7a00b601a5016b01ba02960576
  | 12 => 0xd76d095d035d3bad257a01b60096006f0d7a09690036000feeba06f900f903db
  | 13 => 0x176d005d0bad03bd017a1ae500b500062eba02da00db00390efa0069000300f6
  | 14 => 0x2f6d05eb00bd05ad5eb906db2d7901b902fa02d702e5000016ba001b000906f6
  | _ => 0x5db705dd0bdd3bdd01775eb6005e095e02f700be0bae035e0ef705ae03be3bae

def realize (f : Map) : Script :=
  unpack 8 (row ((f 2).val + 4*(f 3).val) >>> (16*((f 0).val+4*(f 1).val)))

set_option maxHeartbeats 30000000 in
private theorem table :
    ∀ a b c d : State, ∀ i : State,
      eval (realize (perm a b c d)) i=perm a b c d i := by decide +kernel

theorem all (f : Map) (i : State) : eval (realize f) i=f i := by
  have e : perm (f 0) (f 1) (f 2) (f 3)=f := by
    funext j
    rcases ((show ∀ j : State,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) j) with rfl|rfl|rfl|rfl <;> rfl
  have h := table (f 0) (f 1) (f 2) (f 3) i
  rw [e] at h
  exact h

theorem small (f : Map) : (realize f).length≤8 := by
  have l (n x : Nat) : (unpack n x).length≤n := by
    induction n generalizing x with
    | zero => simp [unpack]
    | succ n ih =>
      rw [unpack]
      have k := ih (x/4)
      split <;> simp only [List.length_cons,List.length_nil] <;> omega
  exact l _ _

def program : List Map → Script
  | [] => []
  | f::fs => realize f ++ program fs

def compute : List Map → State → State
  | [],i => i
  | f::fs,i => compute fs (f i)

theorem eval_append (xs ys : Script) (i : State) :
    eval (xs++ys) i=eval ys (eval xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,eval,eval,ih]

theorem compiled (fs : List Map) (i : State) :
    eval (program fs) i=compute fs i := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => rw [program,eval_append,all,ih,compute]

theorem bound (fs : List Map) : (program fs).length≤8*fs.length := by
  induction fs with
  | nil => simp [program]
  | cons f fs ih =>
    rw [program,List.length_append,List.length_cons,Nat.mul_succ]
    have a := small f
    omega

end Rule30.Watched.Control.Motion.Duet
