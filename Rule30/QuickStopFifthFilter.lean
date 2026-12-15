import Rule30.QuickStopRound
import Rule30.QuickStopFilter

/-! To test repeatability of site 5 it suffices to compare seven
positions in two successive cycles. The 128 candidates are stored
as a bit set per spatial word. -/
namespace Rule30.Quick.Stop.Fifth
open Filter (sample)

def phase : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | _ => 10

def position : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 5
  | 10 => 6
  | _ => 7

def key (x : Row) := Watched.pack (List.ofFn (fun i : Fin 7 => run x (phase i.val) 5))

theorem short (x : Row) : key x<128 := by
  have e : key x=key x%2^7 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases a : i<7
    · simp [Nat.testBit_mod_two_pow,a]
    rw [key,Watched.pack_bit,List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
    simp [Nat.testBit_mod_two_pow,a]
  rw [e]
  exact Nat.mod_lt _ (by decide)

theorem key_bit (x : Row) (i : Nat) (l : i<7) :
    (key x).testBit i=run x (phase i) 5 := by
  rw [key,Watched.pack_bit,List.getElem?_eq_getElem (by rw [List.length_ofFn];omega),
    List.getElem_ofFn]
  rfl

def yes : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 6 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 7 => 0xffff0000ffff0000ffff0000ffff0000
  | 8 => 0xffffffff00000000ffffffff00000000
  | 10 => 0xffffffffffffffff0000000000000000
  | _ => 0

def full := 0xffffffffffffffffffffffffffffffff

def allow (t : Nat) (v : Bool) :=
  if position t<7 then (if v then yes t else full ^^^ yes t) else full

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem valid_bit : ∀ i : Fin 128,∀ d : Fin 11, ∀ b : Bool,
    (position d.val<7 → i.val.testBit (position d.val)=b) →
      (allow d.val b).testBit i.val=true := by decide +kernel

theorem measured (x : Row) (d : Nat) (l : d<11) :
    (allow d (run x d 5)).testBit (key x)=true := by
  apply valid_bit ⟨_,short x⟩ ⟨d,l⟩
  intro e
  have z : ∀ i : Fin 11,position i.val<7 → phase (position i.val)=i.val := by
    decide +kernel
  rw [key_bit x _ e,z ⟨d,l⟩ e]

def clock (b : Bool) (d : Nat) := (if b then 0x7cf else (0x7af:Nat)).testBit d

def driver (a b : Bool) (t : Nat) := clock (if t<11 then a else b) (t%11)

structure Sheet where
  size : Nat
  words : Nat
  classes : Nat

def Sheet.cell (s : Sheet) (i : Nat) := (s.words >>> (31*i))%512
def Sheet.mask (s : Sheet) (i : Nat) :=
  (s.classes >>> (128*((s.words >>> (31*i+9))%64)))%2^128
def Sheet.link (s : Sheet) (i : Nat) (b : Bool) :=
  (s.words >>> (31*i+15+8*b.toNat))%256

abbrev Sheet.pass (s u : Sheet) (c : Bool) (t : Nat) :=
  ∀ i : Fin s.size,
    let z := s.cell i.val
    let m := s.mask i.val &&& allow t (z.testBit 2)
    m≠0 → ∀ b : Bool,
      let j := s.link i.val b
      j<u.size ∧ Watched.tick c (entry 9 z b)%512=u.cell j ∧ m &&& u.mask j=m

def Sheet.possible (s : Sheet) (x : Row) (j : Nat) :=
  ∃ i : Fin s.size,sample x 9=s.cell i.val ∧ (s.mask i.val).testBit j=true

theorem Sheet.advance {s u : Sheet} {c : Bool} {x : Row} {t j : Nat}
    (h : s.pass u c t) (p : s.possible x j) (l : x 2=c)
    (a : (allow t (x 5)).testBit j=true) : u.possible (step x) j := by
  obtain ⟨i,g,r⟩ := p
  let m := s.mask i.val &&& allow t ((s.cell i.val).testBit 2)
  have w : m.testBit j=true := by
    have y : (sample x 9).testBit 2=x 5 := Filter.bit x 9 2 (by decide)
    rw [g] at y
    unfold m
    rw [Nat.testBit_and,y,r,a];rfl
  have y : m≠0 := by intro e;simp [e] at w
  obtain ⟨b,f⟩ := Filter.tick x
  obtain ⟨j',v,q⟩ := h i y b
  refine ⟨⟨_,j'⟩,?_,?_⟩
  · rw [f,l,g];exact v
  change m &&& u.mask _=m at q
  have z := congrArg (fun a : Nat => a.testBit j) q
  simp only [Nat.testBit_and,w,Bool.true_and] at z
  exact z

def entrance (x : Nat) := (0x44554455:Nat).testBit (x%32)=true

theorem starts {x : Row} (h : (state true).Holds (low x)) :
    entrance (sample x 9) := by
  have q : sample x 9%32=(low x%128) >>> 2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show 32=2^5 by decide,show 128=2^7 by decide,Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
    by_cases e : i<5
    · rw [Filter.bit _ _ _ (by omega),low_bit x (by omega),
        show (1:Int)+↑(2+i:Nat)=3+↑i by omega]
      simp [e,show 2+i<7 by omega]
    simp [e,show ¬2+i<7 by omega]
  obtain ⟨i,e⟩ := h
  change low x%128=(state true).get i.val at e
  rw [entrance,q,e]
  exact (show ∀ i : Fin (state true).size,
    (0x44554455:Nat).testBit ((state true).get i.val >>> 2)=true by decide +kernel) i

end Rule30.Quick.Stop.Fifth
