import Rule30.BobbinShuntSignal

/-! A three-way switch on a common arriving high. The choice is governed by the sum of the current, independently changeable operands. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {x w : Word} {t u j : Nat} {i : Index} {l r : Bank} {c d : Pair}

def lowPort (t : Nat) (i : Index) (l : Bank) := t+(work l+low i)
def highPort (t : Nat) (i : Index) (l : Bank) := t+(work l+high i)
def channel (d : Pair) : Digit := phase (2+d.1.toNat+d.2.toNat)
def result (d : Pair) : Word :=
  if d.1 then (if d.2 then Z else [false]) else (if d.2 then [false] else X)

theorem packet (d : Pair) : birth (channel d)=result d := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem ports (e : phase t=phi i) (l : Bank) :
    phase (lowPort t i l)=3 ∧ phase (highPort t i l)=3 := by
  rw [lowPort,highPort,phases e,phases e]
  exact (dates i).2.2.2

theorem channels (e : phase u=phi (i+1)) (l : Bank) (d : Pair) :
    phase (u+ldest i l d)=(if d.2 then 4 else 3) ∧
    phase (u+hdest i l d)=channel d := by
  obtain ⟨a,b⟩ := ports e l
  have f := (dates (i+1)).1
  have g := (dates (i+1)).2.1
  rw [highPort] at b
  constructor
  · rw [lowPort] at a
    cases h : d.2
    · rw [ldest,h];exact a
    rw [ldest,h,Bool.toNat_true,←Nat.add_assoc,phase.add,a]
    rfl
  have k := (by decide : ∀p : Digit,p+1=3 → p=2)
  rcases d with ⟨p,q⟩
  cases p <;> cases q
  · apply k (phase _)
    rw [←phase.add,show u+hdest i l (false,false)+1=u+(work l+high (i+1)) by
      simp only [hdest,Bool.toNat_false];omega]
    exact b
  · rw [show hdest i l (false,true)=work l+high (i+1) by
      simp only [hdest,Bool.toNat_true,Bool.toNat_false];omega,b]
    rfl
  · rw [show hdest i l (true,false)=work l+high (i+1) by
      simp only [hdest,Bool.toNat_true,Bool.toNat_false];omega,b]
    rfl
  rw [show hdest i l (true,true)=work l+high (i+1)+1 by
    simp only [hdest,Bool.toNat_true];omega,←Nat.add_assoc,phase.add,b]
  rfl

structure Link (x : Word) (t u : Nat) (i : Index) (l : Bank) (c d : Pair) : Prop
    extends Sent x t u i l c d where
  reads : Reads x t l i d
  first : phase (lowPort t i l)=3
  second : phase (highPort t i l)=3
  lsPhase : phase (u+ldest i l d)=if d.2 then 4 else 3
  hsPhase : phase (u+hdest i l d)=channel d
  answer : Reads x u l (i+1) (inc d)

theorem link (e : phase t=phi i) (g : line source x t=w) (s : SetUp w i l c d)
    (h : u=t+w.length) (a : phase u=phi (i+1)) :
    Link x t u i l c d := by
  have f := send e g s.toPlaced
  rw [←h] at f
  obtain ⟨p,q⟩ := ports e l
  obtain ⟨y,z⟩ := channels a l d
  obtain ⟨m,_⟩ := List.getElem?_eq_some_iff.mp s.b
  obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp s.a
  exact ⟨f,⟨(peek g _ m).trans s.b,(peek g _ n).trans s.a⟩,p,q,y,z,f.next⟩

theorem renew (h : Visible x (l++c::r) i t) :
    Link x t (t+(work (l++c::r)+Ring.cost i)) i l c (data i c) :=
  link h.atPhase h.atWord (unedited i l r c)
    (by rw [pageSize]) (turn h).atPhase

theorem variations (h : Visible x (l++c::r) i t) (d : Pair) :
    let z := force (line source x t) i l d
    (∃y,line source y t=z) ∧ ∀y,line source y t=z →
      Link y t (t+(work (l++c::r)+Ring.cost i)) i l c d := by
  dsimp only
  rw [h.atWord]
  exact ⟨⟨_,(Spool.restart _ _ 0).1⟩,fun _ a =>
    link h.atPhase a (forced (unedited i l r c) d)
      (by rw [forceSize,pageSize]) (turn h).atPhase⟩

theorem chain (l r : Bank) (c : Pair) (n : Nat) :
    let w := l++c::r
    Link (seed w) (time w n) (time w (n+1)) (stage n) l c (value c n) := by
  rw [←Counter.state]
  exact renew (runs _ n)


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
