import Rule30.BobbinRelayRailTwinQuartetLines

/-!
A repeated positive schedule as a literal periodic initial exterior.
Its symbolic fixed point follows from the stream of physical clock
records. The same infinite suffix can be consumed any number of times.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 3800

def Block.cards : Block → Nat
  | .pin _ => 6
  | .ops p => p.length

def Block.put (a b : Bool) : Block → Stream.Program → Stream.Program
  | .pin v => Positive.Slot.putBit (v.read a b)
  | .ops p => Stream.prepend p

theorem Block.early (g : Block) (a b : Bool) (f z : Stream.Program) (m : Nat) (h : m<g.cards) :
    g.put a b f m=g.put a b z m := by
  cases g with
  | pin v => exact Positive.Slot.first [] (v.read a b) f z m h
  | ops p => exact Positive.Slot.early p f z m h

theorem Block.after (g : Block) (a b : Bool) (f : Stream.Program) (m : Nat) :
    g.put a b f (g.cards+m)=f m := by
  cases g with
  | pin v => exact Positive.Slot.tail [] (v.read a b) f m
  | ops p => exact Positive.Slot.after p f m

theorem Block.deck (g : Block) (a b : Bool) (f : Stream.Program) :
    Stream.deck (g.put a b f) 0 0=g.make a b (Stream.deck f 0 0) := by
  cases g with
  | pin v => exact Positive.Slot.logical _ _
  | ops p => exact Stream.preload _ _

namespace Wall

def cards : Line.Word → Nat
  | [] => 0
  | g::p => g.cards+cards p

def put (a b : Bool) : Line.Word → Stream.Program → Stream.Program
  | [] => id
  | g::p => fun f=>g.put a b (put a b p f)

variable {p : Line.Word} {a b : Bool}

theorem nonempty (l : 0<width p) : 0<cards p := by
  induction p with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons g p ih =>
    rw [cards]
    rw [width] at l
    cases g with
    | pin v => simp [Block.cards];omega
    | ops q =>
      cases q with
      | nil =>
        simp only [Block.cards,List.length_nil,Nat.zero_add]
        simp only [Block.width,span,Nat.zero_add] at l
        exact ih l
      | cons g q => simp [Block.cards];omega

theorem early (a b : Bool) (p : Line.Word) (f z : Stream.Program) (m : Nat) (h : m<cards p) :
    put a b p f m=put a b p z m := by
  induction p generalizing m with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons g p ih =>
    simp only [put]
    by_cases l : m<g.cards
    · exact g.early _ _ _ _ _ l
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [g.after,g.after]
    rw [cards] at h
    exact ih _ (by omega)

theorem after (a b : Bool) (p : Line.Word) (f : Stream.Program) (m : Nat) :
    put a b p f (cards p+m)=f m := by
  induction p with
  | nil => rw [cards,Nat.zero_add,put];rfl
  | cons g p ih =>
    simp only [put,cards,Nat.add_assoc,g.after,ih]

theorem deck (a b : Bool) (p : Line.Word) (f : Stream.Program) :
    Stream.deck (put a b p f) 0 0=make a b p (Stream.deck f 0 0) := by
  induction p with
  | nil => rfl
  | cons g p ih => rw [put,g.deck,ih,make]

def code (a b : Bool) (p : Line.Word) (m : Nat) :=
  put a b p Positive.Slot.idle (m%cards p)

theorem unfold_code (_l : 0<width p) (a b : Bool) :
    code a b p=put a b p (code a b p) := by
  funext m
  by_cases h : m<cards p
  · rw [code,Nat.mod_eq_of_lt h]
    exact early _ _ _ _ _ _ h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [after,code,code,Nat.add_mod_left]

def stock (a b : Bool) (p : Line.Word) := Stream.deck (code a b p) 0 0

theorem fixed (l : 0<width p) (a b : Bool) :
    stock a b p=make a b p (stock a b p) := by
  unfold stock
  conv => lhs; rw [unfold_code l,deck]

theorem period (l : 0<width p) (e : time p%15=0) (a b : Bool) (t : Nat) :
    drop (Closure.prepare t (stock a b p)) (width p)=Closure.prepare t (stock a b p) := by
  conv => lhs; rw [fixed l,(layout p a b).replace t _ (fun _=>false),Rec.tail]
  rw [stock,Closure.stock,Closure.stock,Nat.add_mod,e,Nat.add_zero,Nat.mod_mod]

theorem literal (l : 0<width p) (e : time p%15=0) (h : Aligned p) (a b : Bool)
    {t : Nat} (r : t%15=6) (k : Nat) :
    Closure.prepare t (stock a b p) k=(pinout p (k%width p)).read a b := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases d : k<width p
    · rw [Nat.mod_eq_of_lt d]
      conv => lhs;rw [fixed l]
      exact raw _ h r d _ _ _
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
    rw [Nat.add_mod_left]
    exact (congrFun (period l e a b t) m).trans (ih m (by omega))

theorem finite (l : 0<width p) (a b : Bool) (k j : Nat) :
    field (fun _=>p) (fun _=>a) (fun _=>b) k j (stock a b p)=stock a b p := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih => rw [field,ih,←fixed l]

end Wall
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
