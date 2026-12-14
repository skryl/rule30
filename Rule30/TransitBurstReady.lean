import Rule30.TransitBurstData

/-!
At every operation the four raw writes made in the first two ticks
survive to become the four raw operands of the next operation. This
remains true with arbitrary tape to their left. The cache and guards
also have a fixed return law, independent of the entire lower tape.
-/
namespace Rule30.Transit.Burst
open Ruler (frame add origin)

def read (x : Row) := data x (!x 5)
def highBit (x : Row) := x (-↑(read x).addr) ^^ (read x).pad.testBit 0

namespace Port

def Live (p : Port) (x : Row) := Suffix x 0 p.word

namespace Live
variable {p : Port} {x : Row} (h : p.Live x)
include h

private theorem literal :
    x 4=false ∧ x 5= !p.s ∧ (p.s=true → x 6=true) ∧ data x p.s=p := by
  have t := (literals p.s p.d p.e p.q p.v).2
  rcases t with ⟨a,b,c,d,e,q,v,_⟩
  have l (j : Nat) : x j=p.word.testBit j := by
    have r := h ↑j (by omega)
    simpa using r
  refine ⟨(l 4).trans a,(l 5).trans b,fun z => (l 6).trans (c z),?_⟩
  change Port.mk p.s (x ↑(3:Nat)) (x ↑(2:Nat)) (x ↑(1:Nat)) (x ↑(0:Nat))=p
  rw [l,l,l,l,d,e,q,v]

theorem observed : read x=p := by rw [read,h.literal.2.1,Bool.not_not];exact h.literal.2.2.2

theorem result : data (frame x 2) (!p.s)=p.step := by
  obtain ⟨a,b,c,d⟩ := h.literal
  rw [gate _ _ a b c,d]

theorem bit : frame x 2 0=(p.v ^^ p.command) := congrArg Port.v h.result

end Live
end Port

namespace Cache

def Ready (c : Cache) (x : Row) := Suffix x c.p.addr c.payload

theorem program (c : Cache) : evolve c.p.word 128=c.p.step.word := by
  let x := clip c.p.addr c.payload
  have k : Ready c x := start _ _
  have f := (Suffix.future k 128).lower
  have h := Suffix.lower k
  rw [verified,← Port.stays,show c.p.step.addr=c.step.p.addr by rfl,upper] at f
  rw [upper] at h
  exact (h.future 128).exact_word f

theorem advance (c : Cache) (n : Nat) : evolve c.payload (128*n)=(c.after n).payload := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g (w : Nat) (k t : Nat) : evolve w (k+t)=evolve (evolve w k) t := by
      induction t with
      | zero => rfl
      | succ t a => rw [← Nat.add_assoc,evolve,a];rfl
    rw [Nat.mul_succ,g,ih,verified,after]

namespace Ready
variable {c : Cache} {x : Row} (h : c.Ready x)
include h

theorem live : c.p.Live x := by
  have m := Suffix.lower h
  rw [upper] at m
  exact m

theorem first : highBit x=c.b := by
  have a := Suffix.test h c.p.addr (Nat.le_refl _)
  rw [Nat.sub_self,c.first_bit] at a
  rw [highBit,h.live.observed,a]
  exact (show ∀ a b : Bool, (a ^^ b ^^ a)=b by decide) _ _

theorem later (n : Nat) : (c.after n).Ready (frame x (128*n)) := by
  rw [Ready,stable,← advance]
  exact Suffix.future h _

theorem next : c.step.Ready (frame x 128) := h.later 1

theorem marker :
    (x c.p.head=true ∧ HeadContact.Reaches x c.p.head 4) ↔ c.p.carry=true := by
  have u : (x c.p.head=true ∧ HeadContact.Reaches x c.p.head 4) ↔
      x c.p.head=true ∧ x (c.p.head-1)=false ∧
        x (c.p.head-2)=false ∧ x (c.p.head-3)=false := by
    refine and_congr_right fun a => ?_
    rw [HeadContact.reaches_iff a]
    constructor
    · exact fun d => ⟨d _ (by omega) (by omega),d _ (by omega) (by omega),
        d _ (by omega) (by omega)⟩
    rintro ⟨d,e,f⟩ j l r
    have k : j=c.p.head-1 ∨ j=c.p.head-2 ∨ j=c.p.head-3 := by omega
    rcases k with rfl|rfl|rfl <;> assumption
  have t : x c.p.head=c.payload.testBit 4 := by
    rw [Port.head,h _ (by omega),show (4-↑c.p.addr+↑c.p.addr:Int).toNat=4 by omega]
  have s (i : Nat) (v : i≤4) : x (c.p.head-↑i)=c.payload.testBit (4-i) := by
    rw [Port.head,h _ (by omega),show (4-↑c.p.addr-↑i+↑c.p.addr:Int).toNat=4-i by omega]
  rw [u,t,← c.reaches]
  have a : x (c.p.head-1)=c.payload.testBit 3 := s 1 (by decide)
  have b : x (c.p.head-2)=c.payload.testBit 2 := s 2 (by decide)
  have d : x (c.p.head-3)=c.payload.testBit 1 := s 3 (by decide)
  simp [a,b,d,fire,and_assoc]

theorem memory (a : c.p.carry=true) :
    x (-↑c.p.addr)= !c.b ∧ frame x 128 (-↑c.p.addr)=c.b := by
  have e := Suffix.test h c.p.addr (Nat.le_refl _)
  have f := Suffix.test h.next c.step.p.addr (Nat.le_refl _)
  rw [Nat.sub_self,show c.step.p.addr=c.p.addr from c.p.stays] at f
  rw [Nat.sub_self] at e
  exact ⟨e.trans (c.cache a).1,f.trans (c.cache a).2⟩

theorem common {y : Row} {b : Bool} (v : (Cache.mk c.p b).Ready y) :
    ∀ j> -↑c.p.addr, x j=y j := by
  intro j hj
  rw [h _ (by omega),v _ (show j≥ -↑c.p.addr by omega)]
  have a : (j+↑c.p.addr).toNat>0 := by omega
  have bit (z : Bool) : z.toNat.testBit (j+↑c.p.addr).toNat=false := by
    apply Nat.testBit_lt_two_pow
    have u := Nat.pow_le_pow_right (by decide : 0<2) a
    cases z <;> simp <;> omega
  simp only [payload,Nat.testBit_or,Nat.testBit_xor,bit]

end Ready
end Cache

/-- The command persists independently of the rest of memory. -/
theorem retained (p : Port) (x : Row) (h : p.Live x) :
    read x=p ∧ data (frame x 2) (!p.s)=p.step ∧ read (frame x 128)=p.step ∧
    p.step.Live (frame x 128) := by
  have l := Suffix.future h 128
  rw [Cache.program ⟨p,false⟩] at l
  have t : p.step.Live (frame x 128) := l
  exact ⟨h.observed,h.result,t.observed,t⟩

end Rule30.Transit.Burst
