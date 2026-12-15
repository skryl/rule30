import Rule30.CompassQueueFlareCut

/-! Each single discrepancy of the Bell Crest Relay starts the
same one of the two wave profiles. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Bell.Crest.Scan.Relay
open Center.Reverse (word)
open Packet (Has evolve)
open Pulse (Word)

def Wide (x : Row) (a : Int) (b c : Bool) :=
  ∀ i<a+32,x i=field b c (i-a)

variable {x : Row} {a : Int} {b c : Bool}

theorem packedWord {n z : Nat} (h : Has x a n z) : word x a n=z%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases l : i<n
  · rw [decide_eq_true l,Bool.true_and,h i l,Center.word_bit _ _ l]
  rw [decide_eq_false l,Bool.false_and,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem Wide.cell (h : Wide x a b c) : Cell x a b c := fun i l => h i (by omega)

def packet (b c : Bool) := 0x11def11e0e6e65+2^34*b.toNat+2^35*c.toNat

theorem Wide.signal (h : Wide x a b c) (e : (b || !c)=true) :
    Base (run x 22) a 47 ∧ word (run x 22) a 10=(if b && !c then 544 else 320) := by
  have p : ∀ b c : Bool,∀ i : Fin 54,
      (packet b c).testBit i.val=field b c (-22+↑i.val) := by decide +kernel
  have q : Has x (a-22) 54 (packet b c) := by
    intro i l
    rw [h _ (by omega),show a-22+↑i-a= -22+↑i by omega]
    exact p b c ⟨i,l⟩
  have y := q.after 22 (m:=10) (by decide)
  rw [show a-22+↑(22:Nat)=a by omega] at y
  have g := h.cell.armed.start (h.cell.onset e)
  rw [Wave,show center a 0=a by simp [center]] at g
  refine ⟨g.1,?_⟩
  rw [packedWord y]
  cases b <;> cases c <;> first | contradiction | decide +kernel

theorem Wide.single {k : Nat} (h : Wide x (anchor k) b c)
    (e : (b || !c)=true) (f : ¬(b && !c)=true) :
    PulseAt (run x (listen k)) 9 (decide (k%2=1)) := by
  have u : PulseAt (run x 22) (anchor k) false := by
    have v := h.signal e
    rw [if_neg f] at v
    exact v
  have w := u.flight (11*k)
  rw [←run_add,(interval k).1,show 9+143*↑k-13*↑(11*k:Nat)=(9:Int) by omega,
    show 22+26*(11*k)=listen k by unfold listen;omega,
    show (11*k)%2=k%2 by omega,Bool.false_xor] at w
  exact w

theorem singleInput (w : Word) (i : Nat) :
    ¬((Bell.Crest.Scan.Relay.data w i).1 && !(Bell.Crest.Scan.Relay.data w i).2)=true := by
  rw [Bell.Crest.Scan.Relay.data]
  split <;> simp

theorem selected (w : Word) (i : Nat) (v : i≤size w)
    (h : ∀ k<i,Bell.Crest.Scan.Relay.data w k=(false,true)) :
    Wide (Bell.Crest.Scan.Relay.board w) (anchor (size w+i)) (Bell.Crest.Scan.Relay.data w i).1 (Bell.Crest.Scan.Relay.data w i).2 := by
  intro j l
  have u := interval (size w)
  have r := (interval (size w+i)).1
  have g : j<capAt (size w) := by omega
  by_cases e : j<anchor (size w+i)
  · rw [undisturbed w i h j e g,field,if_neg (by omega),if_neg (by omega),background]
  rw [Bell.Crest.Scan.Relay.board,if_pos g,patternAt]
  rw [show (j-anchor (size w)).toNat/143=i by omega]

theorem positive {w : Word} {k : Nat} (f : Form w) (h : Before w (3*k+1))
    (g : Flare.Relay.target.marked (Flare.Relay.atStep w (3*k+1))) :
    PulseAt (run (Bell.Crest.Scan.Relay.code.row w) (listen k)) 9 (decide (k%2=1)) := by
  obtain ⟨b,v,c,rfl⟩ := f
  rw [Bell.Crest.Scan.Relay.encoded]
  rcases alternatives b (v++[c]) with ⟨p,q⟩|⟨i,q⟩
  · subst b
    exact False.elim ((endless v c q _).2 g)
  have u := generated b v c q
  have e : k=v.length+1+i := by
    have z := earlier h u
    by_cases l : k<v.length+1+i
    · exact False.elim ((u.1 _ (by omega)).2 g)
    omega
  have l : i≤size (tape b v c) := by
    have t := within q
    rw [List.length_append,List.length_singleton] at t
    rwa [scale]
  have a := selected (tape b v c) i l (fun j r =>
    Bell.Crest.Scan.Relay.pass (mt (copied b v c j).mp (q.2 j r)))
  rw [scale] at a
  rw [e]
  exact a.single ((copied b v c i).mpr q.1) (singleInput _ _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
