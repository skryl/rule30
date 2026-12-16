import Rule30.CopperLyreBoard

/-! All generated heads through the first flag and through the first of its two children on two parallel rails. Both are literal eight-cell reads. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

open CTS (Program Config initial next)
variable {w u v : Word} {i j q : Nat}

/-- One contiguous physical interval agrees with the whole next eight source bits. -/
def Matches (x : Row) (w : Word) (q i : Nat) : Prop :=
  ∀a : Fin 8,run x (trial (i+1)) (point q (i+1)-1+↑a.val)=
      slot (source w i).tape a.val

theorem rawBit (x : Row) (q i : Nat) (a : Fin 8) :
    (record x q (i+1)).testBit a.val=
      run x (trial (i+1)) (point q (i+1)-1+↑a.val) :=
  Center.word_bit _ _ a.isLt

variable {x : Row}

theorem readRaw (h : Head w i v) (z : Nat) (e : record x q (i+1)=z)
    (l : v.length=8) (m : ∀a : Fin 8,z.testBit a.val=slot v a.val) : Matches x w q i := by
  intro a
  obtain ⟨u,t⟩ := h
  rw [←rawBit,e,m,t]
  change slot v a.val=slot (v++u) a.val
  rw [slot,slot,List.getElem?_append_left (by omega : a.val<v.length)]

theorem readLow (h : Head w i low) (e : record x q (i+1)=124) :
    Matches x w q i := readRaw h _ e rfl (by decide +kernel)

theorem readFlag (h : Mark w i) (e : record x q (i+1)=150) :
    Matches x w q i := readRaw h _ e rfl (by decide +kernel)

def Reads (w : Word) (q i : Nat) : Prop := Matches (board w) w q i

theorem limits (e : w=zeros j++true::u) : j<w.length := by
  rw [e];simp [zeros]

theorem earlier (e : w=zeros j++true::u) (b : i<j) :
    Reads w w.length (w.length+i) ∧ Reads w 0 (2*w.length+i) := by
  have z := before e b
  have a := choose e
  exact ⟨readLow z.1 (ordinary a (by omega)),readLow z.2 (ordinary a (by omega))⟩

theorem later (e : w=zeros j++true::u) :
    Mark w (2*w.length+j) ∧ Reads w w.length (w.length+j) ∧ Reads w 0 (2*w.length+j) := by
  have a := choose e
  obtain ⟨v,t⟩ := twins e
  rw [List.append_assoc] at t
  have c : Mark w (2*w.length+j) := ⟨_,t⟩
  exact ⟨c,readFlag (onset e).1 (marked a (by omega) (by omega)),
    readFlag c (marked a (by omega) (by omega))⟩

theorem negative (n q i : Nat) :
    Reads (zeros (n+1)) q i ∧ record (board (zeros (n+1))) q (i+1)=124 ∧
    First (double (after (board (zeros (n+1))) q (i+1))) (endTime (q+(i+1))) := by
  have z : Head (zeros (n+1)) i low := by
    refine ⟨rowOf n,?_⟩
    rw [steady,rowOf,zerosStep];rfl
  have g : record (board (zeros (n+1))) q (i+1)=124 := by rw [rest,plain]
  exact ⟨readLow z g,g,by rw [rest];exact (endless ..).2.2⟩

end Rule30.Copper.Lyre
