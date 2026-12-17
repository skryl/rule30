import Rule30.GridFeedbackStation

/-!
A fixed initial segment followed by 22 program toggles chooses
one of the 256 three-input functions. The five following cells
are raw inputs. The background one at site -70 is compensated
by the first input toggle.
-/
namespace Rule30.Grid.Feedback.Chain
open Logic (Ternary Library Key Triple)
open Wire (Digits)
open Rotor.Front.Pair.Compass.Four (stripe joinBit)
open Plan.Packed (ones ones_bit)

abbrev Five := Fin 32
def lane (g : Ternary) (h : Five) : Key := ⟨256*h.val+g.val,by omega⟩
def triple (h : Five) : Triple := ⟨h.val%8,by omega⟩

def program : Library
  | 0 => 0xfeffffffffbffb7f7ffffffffffefbfffffffffffbfdfffffbffffffffffefff
  | 1 => 0x5665187a767642c79781d177ec2aaa3501ea76d7e4703f606a465738c765dd31
  | 2 => 0x837f50225113e9df3b4a5f0335dfa2a232ee26eb9d48454f8acac58ffce7b693
  | 3 => 0x7aa6614610a7df2d42b8d8ce799a81d1d35bffa65dd1c1f6f27f29bf6d34d0d6
  | 4 => 0xbc60e52734662a8cae7b8c804ba7c8cd50b7a56911a86598eeb2bcc939ef882d
  | 5 => 0xd1393dd7e30e50a9ab4a03cb4b799d6263e1a6601aead7b621ff2e32ed5379f0
  | 6 => 0x84451697a3b7cbfdf7668abab57ad337e49a249b0598400e066e55f0c35ddc45
  | 7 => 0x1ae58b55b6ec5881e71003a7cfed0e881fd29f0b4ab389440838ea4dddfb5bfd
  | 8 => 0xb6f31f4de842526465aa8cbd57f383baa8108f154463209ff50475f0b2a2a198
  | 9 => 0x73b640559ae566231287fda0287224f3c4538c32620e54e04d5917daac2a3e93
  | 10 => 0xee5c4cd2f13ef3aafa1ec69de6c1054ae4b0ed726de54ed6cbc4e5763fd5f3af
  | 11 => 0x11ac87758b6b289c4601243ae5946b5dab3993c0201930b69a62439b8e2855e2
  | 12 => 0x36cc7bf669d740734634528337d03f48ec402e37473a0457a3cc83b8969e22b5
  | 13 => 0x1047c674a32fe60c231a38ec989fe0e680e2cd6cd735f26344a6f814725b7426
  | 14 => 0x9fe0ceb97f1bd445421265609c36d22c92cb0bbcc43f7c281fbbfb9833c5b56d
  | 15 => 0xec4b8dceb838b05f94072c7ee1bd902ced7e640a550dd27843a59e71896fcf37
  | 16 => 0x49756d66f0e22651fe88085c5ac5debc6b0ac7f3d0a35c3e7150689949f3a022
  | 17 => 0xc665f3632b584faf20f1d56949a99b192b3c6cbf8f18209326ea6c464a5ecefd
  | 18 => 0xef169a516147aa5d375cb05088d6612ba66a80523f1b60310a1c31f093d04f0a
  | 19 => 0x4a2eb3ac264f2135825b283031b9819622b96d155a14b8b1029a5230a2a2a164
  | 20 => 0x312c072042038558186913144080423c4c048890820624ef0429082c31a10310
  | 21 => 0x80420940040200800041110084000000380200000008100421c8810024000020
  | _ => 0

def token (g : Ternary) (j : Nat) := (program j).testBit g.val
def header (g : Ternary) : Key := if token g 0 then 27030 else 38505

def stream (g : Ternary) (h : Five) (w : Digits) : Digits := fun i =>
  if i<21 then token g (i+1)
  else if i<26 then h.val.testBit (i-21) ^^ decide (i=21)
  else w (i-26)

def row (g : Ternary) (h : Five) (w : Digits) := install (header g) 0 (stream g h w)

theorem actual (g : Ternary) (h : Five) (w : Digits) (i : Fin 5) :
    row g h w (-70-↑i.val)=h.val.testBit i.val := by
  have t := literal (header g) 0 (stream g h w) (21+i.val)
  have b : ∀ i : Fin 5,Wire.Beat.clock 0 (-70-↑i.val)=decide (21+i.val=21) := by decide
  dsimp only at t
  rw [show -(49+↑(21+i.val:Nat):Int)= -70-↑i.val by omega,b,stream,
    if_neg (show ¬21+i.val<21 by omega),if_pos (show 21+i.val<26 by omega),
    show 21+i.val-21=i.val by omega] at t
  exact t.trans ((show ∀ a b : Bool,(a ^^ (b ^^ a))=b by decide) _ _)

def blocks (p : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => joinBit 256 (p a) (blocks p (a+1) n)

theorem block (p : Nat → Nat) (a n : Nat) (g : Ternary) (i : Nat) (li : i<n) :
    (blocks p a n).testBit (256*i+g.val)=(p (a+i)).testBit g.val := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [blocks]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,Nat.add_zero,joinBit.here g.isLt]
      rfl
    | succ i =>
      rw [joinBit.later,ih _ _ (by omega),show a+1+i=a+(i+1) by omega]

def spread (q : Nat) := blocks (fun _ => q) 0 32
def truth := blocks (fun i => stripe (i%8) 8) 0 32
def arg (i : Nat) := stripe (8+i) 13

theorem spread_bit (q : Nat) (g : Ternary) (h : Five) :
    (spread q).testBit (lane g h).val=q.testBit g.val :=
  block (fun _ => q) 0 32 g h.val h.isLt

theorem truth_bit (g : Ternary) (h : Five) :
    truth.testBit (lane g h).val=Logic.ternary g (triple h) := by
  have f := block (fun i => stripe (i%8) 8) 0 32 g h.val h.isLt
  rw [Nat.zero_add] at f
  exact f.trans (stripe.correct _ _ _ g.isLt)

theorem narrow (g : Ternary) (h : Five) : (lane g h).val<8192 := by
  unfold lane
  dsimp only
  omega

theorem arg_bit (i : Nat) (g : Ternary) (h : Five) :
    (arg i).testBit (lane g h).val=h.val.testBit i := by
  have e : (lane g h).val >>> 8=h.val := by
    rw [Nat.shiftRight_eq_div_pow]
    unfold lane
    dsimp only
    omega
  rw [arg,stripe.correct _ _ _ (narrow g h),←Nat.testBit_shiftRight,e]

def table : Library := fun j =>
  if j<38 then Logic.fill ((relayCode j).testBit 27030)
  else if j<60 then spread (program (j-38))
  else arg (j-60) ^^^ (if j=60 then ones 8192 else 0)

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem constant : ∀ i : Fin 38,(relayCode i.val).testBit 27030=
    (relayCode i.val).testBit 38505 := by decide +kernel

theorem switch : (relayCode 38).testBit 27030=true ∧
    (relayCode 38).testBit 38505=false := by decide +kernel

theorem first (g : Ternary) (h : Five) (j : Nat) (l : j<39) :
    (table j).testBit (lane g h).val=(relayCode j).testBit (header g).val := by
  by_cases b : j<38
  · rw [table,if_pos b,Logic.fill_bit,header]
    split
    · rfl
    exact constant ⟨j,b⟩
  rw [show j=38 by omega,table,if_neg (by decide),if_pos (by decide),spread_bit,header]
  change token g 0=_
  split
  · next e => exact e.trans switch.1.symm
  next e => exact (Bool.eq_false_iff.mpr e).trans switch.2.symm

theorem rest (g : Ternary) (h : Five) (w : Digits) (i : Nat) (l : i<26) :
    (table (39+i)).testBit (lane g h).val=stream g h w i := by
  rw [table,if_neg (by omega),stream]
  by_cases b : i<21
  · rw [if_pos (show 39+i<60 by omega),if_pos b,spread_bit,show 39+i-38=i+1 by omega]
    rfl
  rw [if_neg (show ¬39+i<60 by omega),if_neg b,if_pos l,Nat.testBit_xor,
    arg_bit,show 39+i-60=i-21 by omega]
  by_cases c : i=21
  · rw [if_pos (by omega),ones_bit,decide_eq_true (narrow g h),decide_eq_true c]
  rw [if_neg (by omega),Nat.zero_testBit,decide_eq_false c]

theorem installed (g : Ternary) (h : Five) (w : Digits) :
    row g h w=Logic.board table 65 (lane g h) 0 w := by
  unfold row install Logic.board
  apply congrArg (Wire.Stream.install 0 (Logic.packet 0))
  funext j
  by_cases a : j=0
  · simp [Logic.tape,a]
  by_cases b : j≤39
  · simp only [Logic.tape,if_neg a,if_pos b,if_pos (show j≤65 by omega)]
    exact (first g h _ (by omega)).symm
  by_cases c : j≤65
  · simp only [Logic.tape,if_neg a,if_neg b,if_pos c,
      show j-1=39+(j-39-1) by omega]
    exact (rest g h w _ (by omega)).symm
  simp only [Logic.tape,if_neg a,if_neg b,if_neg c,stream,
    if_neg (show ¬j-39-1<21 by omega),if_neg (show ¬j-39-1<26 by omega),
    show j-39-1-26=j-65-1 by omega]

end Rule30.Grid.Feedback.Chain
