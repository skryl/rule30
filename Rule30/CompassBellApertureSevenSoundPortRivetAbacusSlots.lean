import Rule30.CompassBellApertureSevenSoundPortRivetAbacusView

/-! The moving indicators trace the position of every independent
seven-letter choice. No count of its written symbols is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data slot)

variable {x : Row} {p : Data} {w : Word} {m n t i : Nat} {u : Bool}

theorem rawAt (v : mark x m t i 4=u)
    (l : ∀r,5≤r → r≤10 → mark x m t i r=false) :
    raw x m t i=block u := by
  simp only [raw,block,v,l 5 (by decide) (by decide),l 6 (by decide) (by decide),
    l 7 (by decide) (by decide),l 8 (by decide) (by decide),l 9 (by decide) (by decide)]

theorem deckAt (a : ∀j : Nat,∀l : j<w.length,Abacus.raw x w.length t j=block w[j])
    (v : i≤w.length) : deck x w.length t i=pack (w.drop i) := by
  unfold deck
  generalize z : w.length-i=n
  induction n generalizing i with
  | zero =>
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    have r := ih (i:=i+1) (by omega) (by omega)
    have l : i<w.length := by omega
    rw [List.range'_succ,List.flatMap_cons,a i l,r,List.drop_eq_getElem_cons l]
    simp only [pack,List.flatMap_cons]

theorem Install.inputView (h : Install x p w) : head x w.length 0 0=input p w := by
  have a : ∀j : Nat,∀l : j<w.length,Abacus.raw x w.length 0 j=block w[j] := by
    intro j l
    exact rawAt (h.initialFlag l).2.2.1 (h.initialFlag l).2.2.2
  obtain ⟨e,f,g,_⟩ := h.raw
  simp [head,deckAt a (i:=0) (by omega),tap,e,f,g,input]

theorem Flags.deck (h : Flags x w t) (l : i≤w.length) :
    Abacus.deck x w.length t i=pack (w.drop i) :=
  deckAt (fun j r=>rawAt (h j r).data (h j r).low) l

theorem Flag.output (h : Flag x m t i u) (n : Nat) :
    Abacus.output x m t i n=issued u n := by
  simp only [Abacus.output,issued,h.left,h.right,h.low 5 (by decide) (by decide),
    h.low 6 (by decide) (by decide)]

theorem Flags.store (h : Flags x w t) (l : i+n≤w.length) :
    Abacus.store x w.length t i n=zeros n := by
  unfold Abacus.store
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have a := h i (by omega)
    have b : ∀u : Bool,issued u 7=[false] := by decide +kernel
    rw [List.range'_succ,List.flatMap_cons,a.output,b,ih (i:=i+1) (by omega)]
    rfl

theorem Primary.fan (h : Primary x p m t) : prior x m t=Abacus.fan p := by
  simp [prior,Abacus.fan,h.a,h.b,h.hi,h.lo]

theorem Primary.head (h : Primary x p w.length t) (v : Flags x w t)
    (l : 0<i) (r : i<3) :
    Abacus.head x w.length t i=phase p w i := by
  rcases show i=1 ∨ i=2 by omega with g|g <;>
    rw [g] <;> simp [Abacus.head,phase,h.a,h.b,h.hi,h.lo,v.deck (i:=0) (by omega)]

theorem Primary.frames (h : Primary x p w.length t) (v : Flags x w t)
    (l : i<w.length) (r : Nat) :
    Abacus.frames x w.length t i r=
      lane w[i] (pack (w.drop (i+1)) ++ Abacus.fan p ++ zeros i) r := by
  rw [Abacus.frames,rawAt (v i l).data (v i l).low,h.fan,
    v.deck (by omega),v.store (by omega),(v i l).output]
  rfl

theorem Select.first (h : Select x p w.length t) (v : Flags x w t) :
    one x w.length t=writeOne p w.length := by
  simp only [one,writeOne,h.none,h.both,h.lo,h.hi,v.store (i:=0) (n:=w.length) (by omega)]

theorem Select.second (h : Select x p w.length t) (v : Flags x w t) :
    two x w.length t=writeTwo p w.length := by
  simp only [two,writeTwo,h.none,h.both,h.lo,h.hi,v.store (i:=0) (n:=w.length) (by omega)]

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
