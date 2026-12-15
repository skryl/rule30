import Rule30.CompassBellCrestTempoFieldCarryClaveWire

/-! The transmitted high produces the literal uncomplemented 0110 on a fixed four-site diagonal. No other phase of the undisturbed receiver can produce that word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {r : Nat → Row} {w : Word} {i j t : Nat} {b : Bool} {d : Edits}

theorem wide (t i : Nat) (l : i<26) :
    run base t i=(Mast.fixed true (phase t)).testBit i := by
  have e := (holds t).2
  simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at e
  have q := congrArg (fun w : Nat => w.testBit i) e.1
  dsimp only at q
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show i<Mast.base true from l),
    Bool.true_and,Center.word_bit _ _ (show i<Mast.width true by change i<32;omega),
    Int.zero_add] at q
  exact q

def diagonal (r : Nat → Row) (t : Nat) : Word :=
  [r t 20,r (t+1) 21,r (t+2) 22,r (t+3) 23]

def template (p : Nat) : Word :=
  [(Mast.fixed true p).testBit 20,(Mast.fixed true ((p+1)%14)).testBit 21,
    (Mast.fixed true ((p+2)%14)).testBit 22,(Mast.fixed true ((p+3)%14)).testBit 23]

def stamp (j : Nat) := tick j+20
def FirstFlag (r : Nat → Row) (t : Nat) :=
  diagonal r t=Siren.flag ∧ ∀s,s<t → diagonal r s≠Siren.flag

theorem forbidden : ∀p : Fin 14,template p.val≠Siren.flag := by decide +kernel

theorem pattern (t : Nat) : diagonal (run base) t=template (phase t) := by
  have k (u i : Nat) (l : i<26) :
      run base (t+u) i=(Mast.fixed true ((phase t+u)%14)).testBit i := by
    rw [wide _ _ l,show phase (t+u)=(phase t+u)%14 by unfold phase;omega]
  change [_ ,run base (t+1) ↑(21:Nat),run base (t+2) ↑(22:Nat),run base (t+3) ↑(23:Nat)]=_
  rw [k 1 _ (by decide),k 2 _ (by decide),k 3 _ (by decide)]
  exact congrArg (fun a => a::_) (wide t 20 (by decide))

theorem Carries.prior (g : Carries r j b) (l : t<stamp j) :
    diagonal r t≠Siren.flag := by
  have e : diagonal r t=diagonal (run base) t := by
    unfold stamp at l
    unfold diagonal
    exact congr (congrArg List.cons ((g 20 (by decide) (by decide)).1 _ l))
      (congr (congrArg List.cons ((g 21 (by decide) (by decide)).1 _ (by omega)))
      (congr (congrArg List.cons ((g 22 (by decide) (by decide)).1 _ (by omega)))
      (congr (congrArg List.cons ((g 23 (by decide) (by decide)).1 _ (by omega))) rfl)))
  rw [e,pattern]
  exact forbidden ⟨phase t,by unfold phase;omega⟩

theorem Carries.raw (g : Carries r j b) (i : Nat) (u : 2≤i) (l : i<26) :
    r (tick j+i) i=((Mast.fixed true (i%14)).testBit i ^^ b) := by
  rw [(g i u l).2,wide _ _ l,show phase (tick j+i)=i%14 by unfold phase tick;omega]

theorem Carries.word (g : Carries r j b) :
    diagonal r (stamp j)=[!b,b,b,!b] := by
  change [r (tick j+20) ↑(20:Nat),r (tick j+21) ↑(21:Nat),r (tick j+22) ↑(22:Nat),
    r (tick j+23) ↑(23:Nat)]=_
  rw [g.raw _ (by decide) (by decide),g.raw _ (by decide) (by decide),
    g.raw _ (by decide) (by decide),g.raw _ (by decide) (by decide)]
  cases b <;> decide

theorem Carries.firstFlag (g : Carries r j b) :
    FirstFlag r (stamp j) ↔ b=true := by
  rw [FirstFlag,g.word,and_iff_left (fun _ l => g.prior l)]
  cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
