import Rule30.WatchedEpisodes
import Rule30.Packet

/-!
An equivalent word machine. Each digit and the next choose one of
thirty-five permutations. Apply it to the previous digit. All positions
act together. The lowest digit is compared with 4, 8 and 12.
-/
namespace Rule30.Watched.Table

abbrev Digit := Fin 16
abbrev Tape := Nat → Digit

def choose (x : Nat) : Nat :=
  match x with
  | 0 => 0x04020103040201050402010301020100 | 1 => 0x07080709070807060708070907080706
  | 2 => 0x0d0c0b0a0d0c0b0a0d0c0b0a0b0c0b0a | 3 => 0x0f0e0f100f0e0f100f0e0f100f0e0f0e
  | 4 => 0x11121113111211111112111311121111 | 5 => 0x0e0f0e0f0e0f0e0e0e0f0e0f0e0f0e0e
  | 6 => 0x140a140a140a140a140a140a140a140a | 7 => 0x16171615161716151617161516171615
  | 8 => 0x19181918191818181918191819181818 | 9 => 0x1b1a1b1c1b1a1a1c1b1a1b1c1b1a1a1a
  | 10 => 0x0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a | 11 => 0x15151517151515171515151715151515
  | 12 => 0x1d1d1d111d1d1d111d1d1d111d1d1d11 | 13 => 0x0e10100e0e10100e0e10100e1010100e
  | 14 => 0x1f1e1f141f1e1e141f1e1f141f1e1e14 | _ => 0x22202116222020162220211621202016

def control (x : Nat) : Nat :=
  match x with
  | 0 => 0xfedcba9876543210 | 1 => 0x98bafedc67541023
  | 2 => 0xdcfeba9832105476 | 3 => 0x76543210ba98fedc
  | 4 => 0x10327654efdc98ab | 5 => 0x76543210fedcba98
  | 6 => 0xefcdba9876542301 | 7 => 0xefcdba9823107645
  | 8 => 0x23017654fedcab89 | 9 => 0xab89fedc76542301
  | 10 => 0xefcdba9854761032 | 11 => 0xcdefba9832105476
  | 12 => 0x45673210fedc98ba | 13 => 0x45673210ba98dcfe
  | 14 => 0xdcfe89ab76542301 | 15 => 0x98bacdef76542301
  | 16 => 0x54760123fedcab89 | 17 => 0xab98fecd32016754
  | 18 => 0x67543201ba89efdc | 19 => 0xefdcba8932016754
  | 20 => 0x2301765498abdcef | 21 => 0xba98efcd10324567
  | 22 => 0x67543201dcfe89ab | 23 => 0x3210674598bacdef
  | 24 => 0x76541032cdfeba89 | 25 => 0x7654103289bafecd
  | 26 => 0x45673210efdc98ab | 27 => 0x45673210ab98dcef
  | 28 => 0xcdefba9867541023 | 29 => 0x23105467ba89cdfe
  | 30 => 0xab89fedc10235467 | 31 => 0xefcdba9810235467
  | 32 => 0xcdfeba8976540123 | 33 => 0x89bafecd76540123
  | _ => 0x01327645fedc89ab

def inverse (x : Nat) : Nat :=
  match x with
  | 0 => 0xfedcba9876543210 | 1 => 0xba98dcfe67540132
  | 2 => 0xdcfeba9810327654 | 3 => 0x32107654fedcba98
  | 4 => 0x67540132ba98dcfe | 5 => 0x76543210fedcba98
  | 6 => 0xefcdba9876542301 | 7 => 0xefcdba9832016754
  | 8 => 0x76542301ba98efcd | 9 => 0xba98efcd76542301
  | 10 => 0xefcdba9854761032 | 11 => 0xcdefba9810327654
  | 12 => 0x76541032cdefba98 | 13 => 0x10327654cdefba98
  | 14 => 0xdcfe89ab76542301 | 15 => 0x89abdcfe76542301
  | 16 => 0x76542301dcfe89ab | 17 => 0xba89efdc23107645
  | 18 => 0x23107645efdcba89 | 19 => 0xefdcba8923107645
  | 20 => 0x01324576ba98efcd | 21 => 0xab89fedc01235476
  | 22 => 0x54760123efdcba89 | 23 => 0x01235476ab89fedc
  | 24 => 0x54673201fedc98ba | 25 => 0x32015467fedc98ba
  | 26 => 0x67540132cdefba98 | 27 => 0x01326754cdefba98
  | 28 => 0xcdefba9867540132 | 29 => 0x1023764589baefdc
  | 30 => 0xba98efcd01324576 | 31 => 0xefcdba9801324576
  | 32 => 0xdcefba8976540123 | 33 => 0xba89dcef76540123
  | _ => 0x76540123ba89dcef

def select (d r : Digit) := (choose d.val >>> (8*r.val))%256

def apply (p : Nat) (l : Digit) : Digit :=
  ⟨(p >>> (4*l.val))%16,Nat.mod_lt _ (by decide)⟩

def act (l d r : Digit) := apply (control (select d r)) l

def priorDigit (w : Tape) : Nat → Digit
  | 0 => 3
  | i+1 => w i

def sweep (w : Tape) : Tape := fun i => act (priorDigit w i) (w i) (w (i+1))

def stop (w : Tape) := w 0=4 ∨ w 0=8 ∨ w 0=12

def view (x : Nat) : Tape := fun i =>
  ⟨(x >>> (4*i))%16,Nat.mod_lt _ (by decide)⟩

theorem range (d r : Digit) : select d r<35 := by decide +revert +kernel

theorem recover (l d r : Digit) :
    apply (inverse (select d r)) (act l d r)=l := by
  have a : ∀ n : Fin 35, ∀ b : Digit,
      apply (inverse n.val) (apply (control n.val) b)=b := by decide +kernel
  exact a ⟨_,range d r⟩ _

def Last (w : Tape) (n : Nat) := w n≠0 ∧ ∀ j>n, w j=0

theorem copy (a : Digit) : act a 0 0=a := by decide +revert +kernel

theorem extends_right {w : Tape} {n : Nat} (h : Last w n) :
    sweep w (n+1)=w n ∧ Last (sweep w) (n+1) := by
  have e : sweep w (n+1)=w n := by
    rw [sweep,priorDigit,h.2 (n+1) (by omega),h.2 (n+1+1) (by omega),copy]
  refine ⟨e,e.symm ▸ h.1,?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i,j=i+1 := ⟨j-1,by omega⟩
  rw [sweep,priorDigit,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega),copy]

open Packet Plan.Packed

private def triple (l d r : Digit) :=
  join 1 4 l.val (join 1 4 d.val r.val)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ l d r : Digit,
    (act l d r).val=evolve (triple l d r) 4%16 := by decide +kernel

theorem literal (x i : Nat) :
    Has (row x) (2+↑(4*i)) 4 (view x i).val := by
  intro k hk
  rw [show (view x i).val=(x >>> (4*i))%2^4 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight,
    show 2+↑(4*i)+↑k=(2:Int)+↑(4*i+k) by omega,read]

private theorem left (x i : Nat) :
    Has (row x) (-2+↑(4*i)) 4 (priorDigit (view x) i).val := by
  cases i with
  | zero =>
    intro j hj
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl
    · rw [priorDigit,row,Watched.left _ _ (by decide)];decide
    · rw [priorDigit,row,Watched.left _ _ (by decide)];decide
    · rw [priorDigit,row,Watched.left _ _ (by decide)];decide
    · rw [priorDigit,row,show (-2:Int)+↑(4*0:Nat)+↑(3:Nat)=1 by decide,edge,Nat.testBit_shiftLeft];simp;decide
  | succ n =>
    rw [priorDigit,show (-2:Int)+↑(4*(n+1))=2+↑(4*n) by omega]
    exact literal _ _

theorem newDigit (w i : Nat) : view (next w) i=sweep (view w) i := by
  have a := left w i
  have b := literal w i
  have c := literal w (i+1)
  rw [show (2:Int)+↑(4*(i+1))=2+↑(4*i)+↑(4:Nat) by omega] at c
  have d := b.append c
  rw [show (2:Int)+↑(4*i)= -2+↑(4*i)+↑(4:Nat) by omega] at d
  have e := (a.append d).after (m:=4) 4 (by decide)
  rw [output] at e
  apply Fin.ext
  rw [sweep,checked]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases u : j<4
  · rw [show (view (next w) i).val=(next w >>> (4*i))%2^4 by rfl,
      show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true u,Bool.true_and,Bool.true_and]
    have v := e j u
    rw [show (-2:Int)+↑(4*i)+↑(4:Nat)+↑j=1+↑(1+(4*i+j)) by omega,right] at v
    rw [Nat.testBit_shiftRight,next,Nat.testBit_shiftRight]
    exact v.symm
  apply Eq.trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (view (next w) i).isLt
    (Nat.pow_le_pow_right (by decide : 0<2) (show 4≤j by omega))))
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<16))
    (Nat.pow_le_pow_right (by decide : 0<2) (show 4≤j by omega)))).symm

theorem generated (w k : Nat) :
    iterateSource sweep (view w) k=view (word w k) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [iterateSource,← funext (newDigit w)]
    exact ih (next w)

theorem sample {w k : Nat} (h : live w k) (i : Nat) :
    Has (run (row w) (4*k)) (2+↑(4*i)) 4 (iterateSource sweep (view w) k i).val := by
  rw [orbit h,generated]
  exact literal _ _

theorem mark_iff (x : Nat) : stop (view x) ↔ done x := by
  have t : ∀ d : Digit, (d=4 ∨ d=8 ∨ d=12) ↔ done d.val := by unfold done;decide +kernel
  rw [stop,t,done,done]
  have e : Match x (view x 0).val 4 := by simpa [view] using initial x 4
  rw [e.mark]

def machine : Simulation sweep stop alarm where
  Rel t x := ∃ w, t=view w ∧ x=row w
  finish := by
    rintro _ _ ⟨w,rfl,rfl⟩ a
    exact sim.finish (c:=w) (x:=row w) rfl ((mark_iff _).mp a)
  advance := by
    rintro _ _ ⟨w,rfl,rfl⟩ a
    have no : mark w=false := by simpa [mark_iff,done] using a
    exact ⟨4,by decide,⟨next w,(funext (newDigit w)).symm,reset _ no⟩,quiet _⟩

theorem correct (w : List Bool) :
    Halts sweep stop (view (pack w)) ↔ alarm.eventually (code.row w) :=
  machine.correct ⟨_,rfl,encoded _⟩

end Rule30.Watched.Table
