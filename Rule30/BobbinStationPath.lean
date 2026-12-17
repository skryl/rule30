import Rule30.BobbinStationLink
import Rule30.Quad.CommandRelayTrace

/-! The four verified storage transfers occur before the designated
test. Varying its delay never changes a positive site before tick 78336. -/
namespace Rule30.Quad.Command.BobbinStation
open Motion (Tape)
open Stream (wire)
open Fresh (assign)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def script := Relay.before++[Op.imply]
def input (n : Nat) (p q : Bool) := load (extend script n) (Pair.word p q)
def report (n : Nat) := 78336+n*272
def afterScript (n : Nat) := supply (waits n)
def oldTail := wire [.erase,.set] Relay.P.wire

theorem shape : Relay.P.ops=script++[.erase,.set] := rfl
theorem count : script.length=288 := by decide +kernel
theorem clean : Op.erase∉script := by decide +kernel

variable (n : Nat) (p q : Bool)

theorem ready : Input (input n p q) (wire script (afterScript n)) true := by
  have h := (entry (extend script n) (Pair.word p q)).1
  rw [supply,extend,Stream.linked] at h
  exact h

theorem reference : Input (Relay.initial p q) (wire script oldTail) true := by
  have h : Input (Relay.initial p q) Relay.P.wire true := prepared _ _ _
  rw [Stream.cyclic,shape,Stream.linked] at h
  exact h

theorem common (t : Nat) (b : t≤78336) :
    Same (run (input n p q) t) (run (Relay.initial p q) t) := by
  apply earlier (ready n p q) (reference p q) _ _ (by rw [count];omega)
  intro i hi
  rw [input,load,Relay.initial,seed,if_neg (by omega),if_neg (by omega)]

theorem literal :
    input n p q 7=p ∧ input n p q 8=q ∧
    ∀ b c : Bool, ∀ i : Int, i≠7 → i≠8 → input n p q i=input n b c i := by
  have h : Same (input n p q) (Relay.initial p q) := common n p q 0 (by decide)
  refine ⟨(h _ (by decide)).trans (Relay.sources p q).1,
    (h _ (by decide)).trans (Relay.sources p q).2.1,?_⟩
  intro b c i a d
  by_cases l : i≤0
  · simp only [input,load,if_pos l]
  have g : Same (input n b c) (Relay.initial b c) := common n b c 0 (by decide)
  exact (h i (by omega)).trans ((Relay.agrees p q b c i a d).trans (g i (by omega)).symm)

/-- A pair enters at two literal sites. Two independent sampled writes
sit in previously blank space, then the joint result appears at site one. -/
theorem inputs :
    let x := input n p q
    run x 8 1=p ∧ run x 552 1=q ∧
    run x 1088 1081=p ∧ run x 1088 537=q ∧ run x 5992 1=Pair.nand p q := by
  obtain ⟨_,_,a,_,b,d,e⟩ := Relay.sources p q
  have u : run (Relay.initial p q) 5992 1=Pair.nand p q := by
    have w := (Relay.launch p q).value
    rw [Relay.node0,←run_add] at w
    exact w
  exact ⟨(common n p q _ (by decide) _ (by decide)).trans a,
    (common n p q _ (by decide) _ (by decide)).trans b,
    (common n p q _ (by decide) _ (by decide)).trans d,
    (common n p q _ (by decide) _ (by decide)).trans e,
    (common n p q _ (by decide) _ (by decide)).trans u⟩

theorem transfer {f g : Nat → Row} {a b c d e : Bool}
    (u : ∀ t≤78336, Same (f t) (g t)) (r : Relay.Events g a b c d e) :
    Relay.Events f a b c d e := by
  unfold Relay.Events at *
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := r
  repeat' first | constructor | exact (u _ (by decide) _ (by decide)).trans (by assumption)

theorem reload :
    Relay.Events (run (input n p q)) (Pair.nand p q) (!p || q)
      (Pair.nand p q) (!q || p) (Pair.nand p q) :=
  transfer (common n p q) (Relay.ordinary p q)

theorem finalBit : run (input n p q) 78336 6=(p && q) := by
  have h : Input (Relay.initial p q) Relay.P.wire true := prepared _ _ _
  have b := (computer h 287).2
  change (!(run (Relay.initial p q) 78336 6))=run (Relay.initial p q) 78072 1 at b
  rw [(Relay.finalAnswers p q).1,Pair.nand] at b
  rw [common n p q 78336 (by decide) 6 (by decide)]
  exact Bool.not_inj b

theorem observes (t : Nat) :
    Pair.detector.fires (run (input n p q) t) ↔ t=report n ∧ (p && q)=true := by
  have h : Input (input n p q) (supply (extend script n)) true :=
    (entry _ _).1
  rw [exit h clean,count,report]
  exact and_congr Iff.rfl (by rw [show 288*272=78336 by decide,finalBit])

end Rule30.Quad.Command.BobbinStation
