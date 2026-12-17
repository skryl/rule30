import Rule30.BobbinShuntRoute
import Rule30.BobbinShuntPlace

/-! A signal records the writing time, sweep boundary, and first high in the packet. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {x w : Word} {t u j : Nat} {i : Index} {l : Bank} {c d : Pair}

def Signal (x : Word) (t u j : Nat) := ∃m, Pulse x t u m ∧ m+child (phase t)=j

theorem Signal.base (q : Signal x t u j) :
    field x (u+(j-1))=some false ∧ field x (u+j)=some true ∧
    (phase t≠4 → field x (u+(j+1))=some false) := by
  obtain ⟨m,p,rfl⟩ := q
  exact ⟨p.left,p.top,p.right⟩

def lowSent (t : Nat) (i : Index) (l : Bank) (c : Pair) := t+(work l+loWriter i c)
def highSent (t : Nat) (i : Index) (l : Bank) (c : Pair) := t+(work l+hiWriter i c)

structure Sent (x : Word) (t u : Nat) (i : Index) (l : Bank) (c d : Pair) : Prop where
  ls : Signal x (lowSent t i l c) u (ldest i l d)
  hs : Signal x (highSent t i l c) u (hdest i l d)
  lp : phase (lowSent t i l c)=kind i c false
  hp : phase (highSent t i l c)=kind i c true

theorem send (e : phase t=phi i) (g : line source x t=w) (s : Placed w i l c d) :
    Sent x t (t+w.length) i l c d := by
  have a : phase (lowSent t i l c)=kind i c false := phases e l _
  have b : phase (highSent t i l c)=kind i c true := phases e l _
  have f := (order i c).2.2.2.2
  have k := (dates (i+1)).1
  have n := (dates (i+1)).2.1
  refine ⟨?_,?_,a,b⟩
  · have r : tally (phase t) (w.take (work l+loWriter i c))+
        child (phase (lowSent t i l c))=ldest i l d := by
      rw [e,a,s.lpos]
    exact ⟨_,relay g s.lo rfl (r.symm ▸ (by unfold ldest;omega : 0<ldest i l d))
      (by change phase (lowSent t i l c)≠3; rw [a];exact f.1),r⟩
  have r : tally (phase t) (w.take (work l+hiWriter i c))+
      child (phase (highSent t i l c))=hdest i l d := by
    rw [e,b,s.hpos]
  exact ⟨_,relay g s.hi rfl (r.symm ▸ (by unfold hdest;omega : 0<hdest i l d))
    (by change phase (highSent t i l c)≠3;rw [b];exact f.2.1),r⟩

theorem Sent.next (s : Sent x t u i l c d) : Reads x u l (i+1) (inc d) := by
  obtain ⟨m,n,_⟩ := s.ls.base
  obtain ⟨a,b,k⟩ := s.hs.base
  have r := k (by rw [s.hp];exact (order i c).2.2.2.2.2.2)
  have f := (dates (i+1)).1
  have g := (dates (i+1)).2.1
  unfold Reads
  constructor
  · change field _ _=some (!d.2)
    cases q : d.2
    · simpa only [ldest,q,Bool.toNat_false,Nat.add_zero] using n
    simpa only [ldest,q,Bool.toNat_true,Nat.add_sub_cancel] using m
  have z : 1≤work l+high (i+1) := by omega
  rcases d with ⟨p,q⟩
  cases p <;> cases q
  · rw [show work l+high (i+1)=hdest i l (false,false)+1 by
      simp only [hdest,Bool.toNat_false];omega]
    exact r
  · exact (show hdest i l (false,true)=work l+high (i+1) by
      simp only [hdest,Bool.toNat_true,Bool.toNat_false];omega) ▸ b
  · exact (show hdest i l (true,false)=work l+high (i+1) by
      simp only [hdest,Bool.toNat_true,Bool.toNat_false];omega) ▸ b
  rw [show work l+high (i+1)=hdest i l (true,true)-1 by
    simp only [hdest,Bool.toNat_true];omega]
  exact a


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
