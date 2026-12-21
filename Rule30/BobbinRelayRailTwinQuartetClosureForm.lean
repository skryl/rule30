import Rule30.BobbinRelayRailTwinQuartetClosure
import Rule30.BobbinRelayRailTwinQuartetPinWeight

/-!
Composition of finite prepared words. A slot's initial sites
are fixed by its own command and the epoch. The arbitrary field
after the Positive.last slot is prepared at the sum of the epochs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 4000

def Form (m : Tape → Tape) (w t : Nat) :=
  ∀r,∃x,∀s,prepare r (m s)=Rec.concat x w (prepare (r+t) s)

variable {m l : Tape → Tape} {w t a b : Nat}

theorem assoc (x y s : Tape) (w a : Nat) :
    Rec.concat x w (Rec.concat y a s)=Rec.concat (Rec.concat x w y) (w+a) s := by
  funext i
  simp only [Rec.concat]
  by_cases h : i<w
  · rw [if_pos h,if_pos (by omega),if_pos h]
  rw [if_neg h,if_neg h]
  by_cases g : i-w<a
  · rw [if_pos g,if_pos (by omega)]
  rw [if_neg g,if_neg (by omega),show i-w-a=i-(w+a) by omega]

theorem Form.append (f : Form m w t) (g : Form l a b) :
    Form (fun s=>m (l s)) (w+a) (t+b) := by
  intro r
  obtain ⟨x,h⟩ := f r
  obtain ⟨y,d⟩ := g (r+t)
  refine ⟨Rec.concat x w y,fun s=>?_⟩
  rw [h,d,assoc,Nat.add_assoc]

theorem Form.replace (f : Form m w t) (r : Nat) (s u : Tape) :
    prepare r (m s)=Rec.concat (prepare r (m u)) w (prepare (r+t) s) := by
  obtain ⟨x,h⟩ := f r
  rw [h,h]
  funext i
  simp only [Rec.concat]
  split <;> rfl

theorem Form.blank : Form (fun s=>s) 0 0 := by
  intro r
  refine ⟨fun _=>false,fun s=>?_⟩
  funext i
  simp [Rec.concat]

theorem Form.single (g : Card) : Form g.slot g.span g.time :=
  fun r=>⟨g.raw r,fun s=>raw g s r⟩

theorem Form.ops (p : List Op) : Form (load p) (span p) (ticks p) := by
  induction p with
  | nil => exact blank
  | cons g p ih => exact (single g.card).append ih

def loader (c : Bool) (s : Tape) := Port.enter.slot (load (selector c) s)

theorem Form.loader (c : Bool) : Form (Closure.loader c) 1201 887 := by
  have h := (single Port.enter).append (ops (selector c))
  rw [(select false c).1,(select false c).2.1] at h
  exact h



def bit (v : Bool) (s : Tape) := (Positive.front v).slot (Positive.back.slot (load Positive.last s))
theorem Form.bit (v : Bool) : Form (Closure.bit v) 2626 1965 := by
  have e := (single (Positive.front v)).append ((single Positive.back).append (ops Positive.last))
  rw [show (Positive.front v).span=512 by rfl,show (Positive.front v).time=390 by rfl] at e
  exact e

namespace Weighted

def body (f : Positive.Bits) : Nat → Nat → Tape → Tape
  | _,0,s => s
  | k,j+1,s => bit (f k) (load Positive.Weight.gates (body f (k+1) j s))

theorem shape (f : Positive.Bits) (k j : Nat) :
    Form (body f k j) (4376*j) (3270*j) := by
  induction j generalizing k with
  | zero => exact Form.blank
  | succ j ih =>
    have h := (Form.bit (f k)).append ((Form.ops Positive.Weight.gates).append (ih (k+1)))
    rw [Positive.Weight.width,Positive.Weight.tick,
      show 2626+(1750+4376*j)=4376*(j+1) by omega,
      show 1965+(1305+3270*j)=3270*(j+1) by omega] at h
    exact h

def field (f : Positive.Bits) (j : Nat) (s : Tape) := bit true (bit true (body f 0 j s))

theorem layout (f : Positive.Bits) (j : Nat) :
    Form (field f j) (5252+4376*j) (3930+3270*j) := by
  have h := (Form.bit true).append ((Form.bit true).append (shape f 0 j))
  rw [←Nat.add_assoc,←Nat.add_assoc] at h
  exact h

theorem suffix (f : Positive.Bits) (k j : Nat) :
    body f k j (Positive.Weight.tail f (k+j) 0)=Positive.Weight.tail f k 0 := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [body,show k+(j+1)=k+1+j by omega,ih]
    conv => rhs; rw [Positive.Weight.tail,Positive.Slot.tape,Positive.Slot.unfold_code,
      Positive.Slot.layer,Positive.Slot.logical,Stream.preload]
    rfl

theorem continuation (f : Positive.Bits) (j : Nat) :
    field f j (Positive.Weight.tail f j 0)=Stream.deck (Positive.Weight.program f) 0 0 := by
  have e := suffix f 0 j
  rw [Nat.zero_add] at e
  rw [field,e,Positive.Weight.program,Positive.Slot.logical,Positive.Slot.logical]
  rfl

end Weighted
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure
