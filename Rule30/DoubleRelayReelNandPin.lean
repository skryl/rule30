import Rule30.DoubleRelayReelNandRun

/-!
Only sites three and seven contain variable data. At any visit one
can toggle either or both, preserving the whole western program and
all other sites. Exact sensitivity and persistence are proved below.
-/
namespace Rule30.DoubleRelay.Reel.Nand
open Packet Routing Routing.Op
set_option Elab.async false

def xor (p m : Pair) : Pair := (p.1 ^^ m.1,p.2 ^^ m.2)
def patch (x : Row) (m : Pair) : Row := fun i =>
  if i=3 then x i ^^ m.1 else if i=7 then x i ^^ m.2 else x i
def one (b : Bool) : Pair := (!b,b)
def pin (b : Bool) : Int := if b then 7 else 3

variable {x y : Row} {p : Pair}

theorem outside (x : Row) (m : Pair) (i : Int) (a : i≠3) (b : i≠7) :
    patch x m i=x i := by simp [patch,a,b]

theorem literal (x : Row) (b : Bool) : patch x (one b)=Recurrent.toggle x (pin b) := by
  funext i
  by_cases a : i=3
  · subst i
    cases b <;> simp [patch,one,pin,Recurrent.toggle]
  by_cases z : i=7
  · subst i
    cases b <;> simp [patch,one,pin,Recurrent.toggle]
  rw [outside _ _ _ a z]
  cases b <;> simp [pin,Recurrent.toggle,a,z]

theorem only (x : Row) (b : Bool) (i : Int) :
    patch x (one b) i ≠ x i ↔ i=pin b := by
  rw [literal]
  exact Recurrent.toggle_one _ _ _

theorem preserved (h : LeftEq x y) (m : Pair) : LeftEq (patch x m) y := by
  intro i hi
  rw [outside _ _ _ (by omega) (by omega),h _ hi]

theorem packet.patch (d : packet x p) (m : Pair) : packet (Nand.patch x m) (xor p m) := by
  intro i hi
  have e := fixed ⟨i,hi⟩ (xor p m)
  have f := fixed ⟨i,hi⟩ p
  dsimp only at e f
  rw [Nand.patch,← d i hi,e,f]
  by_cases a : i=3
  · subst i
    simp [xor]
  by_cases b : i=7
  · subst i
    simp [xor]
  simp [a,b,show (i:Int)≠3 by omega,show (i:Int)≠7 by omega]

theorem Live.change (h : Live x p) (m : Pair) : Live (patch x m) (xor p m) :=
  ⟨preserved h.west m,h.data.patch m⟩

theorem Live.edit (h : Live x p) (k : Nat) (m : Pair) (j : Nat) :
    read (frame (patch (frame x k) m) j)=states (xor (read (frame x k)) m) j := by
  rw [(h.again k).data.read]
  exact ((((h.again k).change m).again j).data.read)

theorem Live.intervention (h : Live x p) (k : Nat) (b : Bool) :
    let z := frame x k
    let y := Recurrent.toggle z (pin b)
    (frame y 1 3 ≠ frame z 1 3 ↔ z (pin (!b))=true) ∧
    (frame y 1 7 ≠ frame z 1 7 ↔ b=false) := by
  have q := h.again k
  have e (p : Pair) (b : Bool) :
      ((update (xor p (one b))).1≠(update p).1 ↔ (if b then p.1 else p.2)=true) ∧
      ((update (xor p (one b))).2≠(update p).2 ↔ b=false) := by
    obtain ⟨a,c⟩ := p
    decide +revert +kernel
  have z := (q.change (one b)).next.data.read
  have t := q.next.data.read
  have u := e (states p k) b
  rw [← z,← t,← q.data.read,literal] at u
  simp only [read] at u
  cases b <;> simpa only [pin,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] using u

/-- The only collision of the first transition merges 00 and 01.
After that transition the three remaining states form a three-cycle. -/
theorem cycle (p : Pair) : update (update (update (update p)))=update p := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem distinct (p r : Pair) (j : Nat) :
    states p (j+1)=states r (j+1) ↔ update p=update r := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih =>
    rw [← ih]
    change update (states p (j+1))=update (states r (j+1)) ↔ _
    constructor
    · intro e
      have g := congrArg (fun z => update (update z)) e
      dsimp only at g
      rw [states,states,cycle,cycle] at g
      exact g
    · exact congrArg update

theorem Live.persistent (h : Live x p) (k : Nat) (b : Bool) (j : Nat) :
    let z := frame x k
    let y := Recurrent.toggle z (pin b)
    read (frame y (j+1)) ≠ read (frame z (j+1)) ↔ b=false ∨ z 3=true := by
  dsimp only
  rw [← literal,h.edit,(h.again k).data.read,((h.again k).again _).data.read,
    ne_eq,distinct]
  have e (p : Pair) (b : Bool) :
      update (xor p (one b))≠update p ↔ b=false ∨ p.1=true := by
    obtain ⟨a,c⟩ := p
    decide +revert +kernel
  rw [show frame x k 3=(states p k).1 from congrArg Prod.fst (h.again k).data.read]
  exact e _ _

/-- Both following experiments are causal whenever the unedited packet
holds 11. Such a visit occurs in every three consecutive visits after
the first. -/
theorem Live.both (h : Live x p) (k : Nat) :
    ∃ j, k+1≤j ∧ j≤k+3 ∧ read (frame x j)=(true,true) ∧
      ∀ b, frame (Recurrent.toggle (frame x j) (pin b)) 1 3≠frame (frame x j) 1 3 := by
  have e (p : Pair) : update p=(true,true) ∨
      update (update p)=(true,true) ∨ update (update (update p))=(true,true) := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  have a : ∃ j, k+1≤j ∧ j≤k+3 ∧ states p j=(true,true) := by
    rcases e (states p k) with z|z|z
    · exact ⟨k+1,by omega,by omega,z⟩
    · exact ⟨k+2,by omega,by omega,z⟩
    · exact ⟨k+3,by omega,by omega,z⟩
  obtain ⟨j,l,u,z⟩ := a
  have w := (h.again j).data.read.trans z
  refine ⟨j,l,u,w,fun b => (h.intervention j b).1.mpr ?_⟩
  cases b
  · exact congrArg Prod.snd w
  · exact congrArg Prod.fst w

end Rule30.DoubleRelay.Reel.Nand
