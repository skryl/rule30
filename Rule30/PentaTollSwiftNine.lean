import Rule30.PentaTollSwiftQueue
import Rule30.PentaTollSwiftUniversal

/-! A second fixed Swift labeling. The same Rule 30 station now
needs a raw copy with expansion nine and a fixed periodic choice
of one trit per slot. Production of these returns is a hypothesis. -/
namespace Rule30.Penta.Toll.Swift.Nine
open DoubleRelay.Bobbin
open Triad (Token)
set_option Elab.async false

def alphabet {n : Nat} (p : Counter.Program (Fin n)) (d : Token (Fin n)) :
    Code (Token (Fin n)) where
  depth := Penta.depth (Pitch.table n)
  positive := Nat.zero_lt_succ _
  encode := Penta.address (Pitch.table n)
  decode l := ((Pitch.table n)[Penta.value l]?).getD d
  width a := Penta.bits.size _ _
  inverse a := by
    have m := Pitch.member a
    have h : (Pitch.table n).idxOf a<2^Penta.depth (Pitch.table n) :=
      Nat.lt_trans (List.idxOf_lt_length m) Nat.lt_log2_self
    rw [Penta.address,Penta.bits.exact _ _ h,Penta.index m]
    rfl
  edge a i := (panel p a).atIndex i

theorem admittedHigh {x : Row} {p : Program} (e : Fits x p)
    (k : Nat) (h : voice x k=true) : receive p x (k/3)=true := by
  cases b : receive p x (k/3) with
  | true => rfl
  | false =>
    have dark (m : Kind) (q : Bool) : m.bits (q,false)=[false,false,false] := by
      cases m <;> cases q <;> decide
    have d := (e.effect (k/3)).output
    rw [pair,b,dark] at d
    simp only [lights,←run_add,List.cons.injEq,and_true] at d
    rw [voice,offset] at h
    split at h
    · rw [d.1] at h;contradiction
    split at h
    · rw [d.2.1] at h;contradiction
    rw [d.2.2] at h;contradiction

theorem noSpontaneous {x : Row} {p : Program} (e : Fits x p)
    (k : Nat) (h : voice x k=true) : pickup x (k/3)=true := by
  rw [←readBack]
  exact (Bool.and_eq_true _ _).mp (admittedHigh e k h) |>.2

def fixed := alphabet Universal.program Pitch.dummy
def unit (s : Two.Config (Fin Universal.size)) : Sender (Fin Universal.size) :=
  ⟨Universal.program,s,fixed.address,fun _ => true⟩

def cards := (unit Station.template.s).program

theorem periodic : Repeats cards fixed.period := by
  refine ⟨fixed.pos,fun j => ?_⟩
  have a := fixed.sameAddress j 1
  rw [Nat.mul_one] at a
  simp only [cards,unit,Sender.program,a]

def stock (r : Period) := input cards fixed.period r

def Routes (p : Two.CM.Table) (σ : Two.CM.State) (x : Row) :=
  fixed.Pipe (Triad.beginAt (Triad.instanceFor p σ)) (pickup x) (voice x)

variable (p : Two.CM.Table) (σ : Two.CM.State) (x : Row)

theorem ordered (e : Fits x cards) (r : Routes p σ x) :
    ((unit (Triad.instanceFor p σ)).flow x).Ordered := by
  intro k
  let w := Triad.beginAt (Triad.instanceFor p σ)
  refine ⟨fixed.period*w.length+3*k,?_⟩
  change Eye.record fixed.address (contacts x) 0 _=w++Eye.record fixed.target (voice x) 0 k
  rw [readBack]
  exact Code.Pipe.fifo r (Eye.begins _) (noSpontaneous e) k

theorem stationary (east : Period) (w : List Bool) (g : Routes p σ ((stock east).row w)) :
    let y := (stock east).row w
    (∀t,sparse (run y) t ↔ plate.fires (run y t)) ∧
    (plate.eventually y ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run y) t) ↔ Two.CM.Terminates p σ) := by
  let u := unit (Triad.instanceFor p σ)
  have e : Fits ((stock east).row w) cards := periodic.ready east w
  have o := ordered p σ _ e g
  exact ⟨fun t => (e.every t).1,(u.alarm e o).trans (Triad.universal p σ),
    (u.repeated e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Nine
