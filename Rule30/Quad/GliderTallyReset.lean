import Rule30.Quad.GliderTallyZero

/-! The more sensitive late read needs a correlation preserved
from 62 ticks before the two possible interventions. Carry the
admissible words across the intervention without changing any of
the bits on which the mask depends. -/
namespace Rule30.Quad.Glider.Tally
open Ruler Packet Plan.Packed
open Center.Reverse (word)
open Center.Masks (full)

def put (x : Row) (k : Int) (a b : Bool) :=
  Courier.set (Courier.set x (k+1145) a) (k+1144) b

variable {x : Row} {k l : Int} {d n w m u v t r : Nat} {a b : Bool}

theorem putBits (x : Row) (k : Int) (a b : Bool) :
    put x k a b (k+1145)=a ∧ put x k a b (k+1144)=b ∧
    ∀ i,i≠k+1145 → i≠k+1144 → put x k a b i=x i := by
  refine ⟨?_,?_,?_⟩
  · rw [put,Courier.set,if_neg (by omega),Courier.set,if_pos rfl]
  · rw [put,Courier.set,if_pos rfl]
  intro i lo hi
  rw [put,Courier.set,if_neg hi,Courier.set,if_neg lo]

theorem putOriginal (h : x (k+1145)=a) (g : x (k+1144)=b) : put x k a b=x := by
  funext i
  obtain ⟨u,v,e⟩ := putBits x k a b
  by_cases f : i=k+1145
  · rw [f,u,h]
  by_cases m : i=k+1144
  · rw [m,v,g]
  exact e i f m

private theorem putBit (w i : Nat) (a b : Bool) :
    (putPair w a b).testBit i=if i=1144 then b else if i=1145 then a else w.testBit i := by
  simp only [putPair,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases e : i<1144
  · simp [show ¬i≥1144 by omega,show i≠1144 by omega,show i≠1145 by omega]
  by_cases f : i=1144
  · rw [f]
    cases a <;> cases b <;> simp
  by_cases g : i=1145
  · rw [g]
    cases a <;> cases b <;> simp <;> cases z : w.testBit 1145 <;> decide
  have p : 2^2≤2^(i-1144) := Nat.pow_le_pow_right (by decide) (by omega)
  have z : (2*a.toNat+b.toNat).testBit (i-1144)=false := Nat.testBit_lt_two_pow
    (by cases a <;> cases b <;> simp <;> omega)
  have y : (3:Nat).testBit (i-1144)=false := Nat.testBit_lt_two_pow (by omega)
  simp [y,z,f,g]

theorem reload (h : Has x k n w) (a b : Bool) : Has (put x k a b) k n (putPair w a b) := by
  intro i hi
  rw [putBit,h _ hi]
  simp only [put,Courier.set,show k+↑i=k+1144 ↔ i=1144 by omega,
    show k+↑i=k+1145 ↔ i=1145 by omega]

private theorem extra (e : k+1145<l) (a b : Bool) (d : Nat) :
    word (put x k a b) l d=word x l d := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    rw [word,word,(putBits ..).2.2 _ (by omega) (by omega),ih (by omega)]

private def demand (d m v r : Nat) (n u w : Nat) : Nat → Nat
  | 0 => if n=m ∧ agree m u v then r else 0
  | t+1 =>
    let c := w &&& 15
    Table.back d n u c (demand d m v r (n-2+c) (update 1 u) (w >>> 4) t)

private theorem collect (h : Frontier.Reach x k d n u (demand d m v r n u w t)) :
    Frontier.Reach (frame x t) k d m v r := by
  induction t generalizing x n u w with
  | zero =>
    rw [demand] at h
    split at h
    next ok =>
      obtain ⟨rfl,p⟩ := ok
      rw [origin]
      exact ⟨h.known.replace (Nat.le_refl _) p,h.extra⟩
    have bad := h.extra
    simp at bad
  | succ t ih =>
    rw [demand] at h
    obtain ⟨_,z⟩ := Table.advance h
    rw [show t+1=1+t by omega,add]
    exact ih z

private def crest := spot (.probe true false) 973 1286
private def base := spot (.probe true false) 1035 1206
private def edited := resetAt (.probe true false) 1206 false true
private def result := resultAt (.probe true false) 1206 false true

private def lateMask := Table.need 1113 result.raw 11 1079 1206 edited.raw
  0x100111111020020020200020002011011020011102002000200111000202021130 67

private def directions := 0x20002002020102040200102020111111001100200000200201110101102000

set_option maxRecDepth 64000 in
set_option maxHeartbeats 8000000 in
private theorem witness :
    demand 11 1206 base.raw lateMask 1286 crest.raw directions 62=full 11 := by decide +kernel

set_option maxRecDepth 18000 in
theorem reply21 (h : Input x k true false) :
    Has (frame (put (frame x 1035) k false true) 67) k 1113
      (resultAt (.probe true false) 1206 false true).raw := by
  have a : Has (frame x 973) k 1286 crest.raw := by
    have z := (ridgePass h.middle).2
    change Has (frame (frame x 890) 83) k 1286 crest.raw at z
    rwa [←add] at z
  have g : Frontier.Reach (frame x 1035) k 11 1206 base.raw lateMask := by
    rw [show 1035=973+62 by decide,add]
    apply collect (n:=1286) (u:=crest.raw) (w:=directions)
    rw [witness]
    exact Frontier.begin 11 a
  have e : Frontier.Reach (put (frame x 1035) k false true) k 11 1206 edited.raw lateMask :=
    ⟨reload g.known false true,by rw [extra (by omega)];exact g.extra⟩
  unfold lateMask at e
  exact (Table.satisfy e).2

end Rule30.Quad.Glider.Tally
