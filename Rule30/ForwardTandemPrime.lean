import Rule30.ForwardTandemAppend
import Rule30.ForwardDelayClock

/-!
Read the header once on the original orbit. Put both cursors on
the first strobe. Hold the main one while the other consumes the
initial symbols with no appends. Its first empty decision parks
the rear at the scale required by the complete input word.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (panel phase data body code)
open Queue.Echo (rows)
open Pulse (Word)
open CTS (Program)
open ForwardSlice (Device device)

def unpack : Nat → Nat → Word
  | 0,_ => []
  | k+1,m => decide (m%8=6)::unpack k (m/8)

def load (size d : Nat) (x : Row) : Device := ⟨size,Tally.stored d 1 x⟩

def item (d : Device) (i : Nat) (b : Bool) :=
  unpack (d.room (3*i) b/3) (d.amount (3*i) b)

theorem serial (w : Word) : unpack w.length (body w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,body,unpack]
    have e : decide ((4+2*b.toNat+8*body w)%8=6)=b := by
      cases b <;> simp [Bool.toNat] <;> omega
    rw [e,show (4+2*b.toNat+8*body w)/8=body w by cases b <;> simp [Bool.toNat] <;> omega,ih]

theorem loaded (p : Program) (w : Word) :
    load p.size (data p).length ((code p).row w)=device p := by
  rw [load,Queue.encoded,Queue.install,Queue.Panel.deck,Queue.panel,Queue.retained]
  rfl

theorem instruction (p : Program) (j : Nat) (b : Bool) :
    item (device p) (phase p j).val b=Queue.production p j b := by
  rw [item,(ForwardDelay.entries p j b).1,(ForwardDelay.entries p j b).2,
    Nat.mul_div_cancel_left _ (by decide),serial]

inductive Prepare (L : Film) : Cursor → Cursor → Prop
  | last {a c} : Read L a none c → Prepare L a c
  | step {a b c x} : Read L a (some x) b → Prepare L b c → Prepare L a c

def Start (L : Film) (a c : Cursor) :=
  a.time=1 ∧ Find (L 1) (-3) a.ray ∧ Prepare L a c

variable {L : Film} {p : Program} {a b c d : Cursor} {n : Nat} {w : Word}

theorem Prepare.unique (f : Prepare L a c) (g : Prepare L a d) : c=d := by
  induction f generalizing d with
  | last h =>
    cases g with
    | last k => exact (h.unique k).2
    | step k _ => have := (h.unique k).1;contradiction
  | step h _ ih =>
    cases g with
    | last k => have := (h.unique k).1;contradiction
    | step k l =>
      obtain rfl := (h.unique k).2
      exact ih l

theorem Start.unique (f : Start L a c) (g : Start L b d) : a=b ∧ c=d := by
  have z : a=b := by
    cases a;cases b
    exact (Cursor.mk.injEq ..).mpr ⟨f.1.trans g.1.symm,f.2.1.unique g.2.1⟩
  subst b
  exact ⟨rfl,f.2.2.unique g.2.2⟩

theorem prepare (h : Aligned p L a (opening n w)) :
    ∃ c, Prepare L a c ∧ Docked p L a c n w := by
  induction w generalizing a n with
  | nil =>
    obtain ⟨c,g,u⟩ := vacant h
    rw [show 3*n=Queue.limit (3*n) [] by simp [Queue.limit]] at u
    exact ⟨c,.last g,h,u⟩
  | cons b w ih =>
    obtain ⟨d,f,g⟩ := pop h
    obtain ⟨c,l,_,k⟩ := ih g
    rw [Nat.mul_succ,←Queue.consLimit _ b w] at k
    exact ⟨c,.step f l,h,k⟩

theorem begin (p : Program) (w : Word) :
    let L := rows (data p).length ((code p).row w)
    ∃ a c, Start L a c ∧ Docked p L a c 0 w := by
  let L := rows (data p).length ((code p).row w)
  let a : Cursor := ⟨1,(panel p).tap (level 0 w)⟩
  have h : ∀ t, L (a.time+t)=(panel p).stream (opening 0 w+t) := by
    intro t
    have f := (panel p).clock (Queue.launch 0 w) (1+t)
    rw [←Nat.add_assoc] at f
    unfold L
    rw [rows,Queue.encoded]
    exact f
  have g : High (L 1) a.ray := by
    rw [show L 1=(panel p).stream (opening 0 w) from h 0]
    exact headRay ..
  have z : Aligned p L a (opening 0 w) := ⟨Nat.add_pos_left (Queue.range ..).1 _,h,g⟩
  obtain ⟨c,f,v⟩ := prepare z
  exact ⟨a,c,⟨rfl,g.find (by have := g.1;omega) (by decide),f⟩,v⟩

end Rule30.ForwardTandem
