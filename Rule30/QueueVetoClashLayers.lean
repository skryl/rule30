import Rule30.QueueVetoClashTile

/-! Assemble every pair in order. The two timer banks contribute
opposite width changes. At the next sweep the front bank contains
only live records and the rear bank contains only expiring ones. -/
namespace Rule30.QueueVeto.Clash
open Compare (Pairs same Board)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (X Y)
open ForwardLoom.Bobbin.Fifo (State Digit Tape scan children send phase sweep printed load turn turns)
open ForwardLoom.Bobbin.Fifo.Clash (nums chunk tags)
open Rotor.Front.Pair.Compass.Queue.Binary (age body)
open Bobbin (program)
set_option maxRecDepth 8192

def front (ps : Pairs) := ps.flatMap fun p => rep (primary p) 4
def back (ps : Pairs) := ps.flatMap fun p => rep (backing p) 9
def bank (ps : Pairs) := front ps++rep (chunk true) (80*ps.length)++marker++back ps
def first (ps : Pairs) := ps.flatMap fun p => rep (headBlock p) 4
def last (ps : Pairs) := ps.flatMap fun p => rep (tailBlock p) 9
def second (ps : Pairs) := first ps++many 3 (80*ps.length)++packet++last ps
def remain (ps : Pairs) := many 1 (20*bad ps)
def depart (ps : Pairs) := many 3 (5*(1+9*(ps.length-bad ps)))
def third (ps : Pairs) := remain ps++depart ps

variable (ps : Pairs)

theorem lengths : (front ps).length=480*ps.length ∧ (back ps).length=1620*ps.length := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [front,List.flatMap_cons,←front,back,List.flatMap_cons,←back,
      List.length_append,List.length_append,repeated,repeated,(shape p).1,(shape p).2,
      ih.1,ih.2,List.length_cons]
    omega

theorem bankLength : (bank ps).length=2580*ps.length+90 := by
  simp only [bank,List.length_append,(lengths ps).1,(lengths ps).2,
    repeated,show marker.length=90 from rfl,show (chunk true).length=6 from rfl]
  omega

theorem early : Step (nums (front ps)) (first ps) (640*ps.length) ∧
    Step (nums (back ps)) (last ps) (2340*ps.length) := by
  induction ps with
  | nil => exact ⟨Step.empty,Step.empty⟩
  | cons p ps ih =>
    rw [front,List.flatMap_cons,←front,back,List.flatMap_cons,←back,
      first,List.flatMap_cons,←first,last,List.flatMap_cons,←last,
      numsAppend,numsAppend,numsRep,numsRep,List.length_cons,
      show 640*(ps.length+1)=160*4+640*ps.length by omega,
      show 2340*(ps.length+1)=260*9+2340*ps.length by omega]
    exact ⟨((headOne p).manySteps 4).append ih.1,((tailOne p).manySteps 9).append ih.2⟩

theorem release : Step (nums (bank ps)) (second ps) (3780*ps.length+150) := by
  have pad := quietOne.manySteps (80*ps.length)
  rw [show ([3] : Tape)=many 3 1 from rfl,copies,Nat.one_mul] at pad
  rw [bank,numsAppend,numsAppend,numsAppend,numsRep,second,
    show 3780*ps.length+150=640*ps.length+10*(80*ps.length)+150+2340*ps.length by omega]
  exact ((((early ps).1.append pad).append markOne).append (early ps).2)

theorem firstStep : Step (first ps) (remain ps) (40*ps.length+80*bad ps) := by
  induction ps with
  | nil => exact Step.empty
  | cons p ps ih =>
    have e := ((headTwo p).manySteps 4).append ih
    rw [copies,remain,sum] at e
    rw [first,List.flatMap_cons,←first,remain,List.length_cons,
      show bad (p::ps)=(p.1 != p.2).toNat+bad ps by cases p;rfl,
      show 20*((p.1 != p.2).toNat+bad ps)=5*(p.1 != p.2).toNat*4+20*bad ps by omega,
      show 40*(ps.length+1)+80*((p.1 != p.2).toNat+bad ps)=
        (10+20*(p.1 != p.2).toNat)*4+(40*ps.length+80*bad ps) by omega]
    exact e

theorem lastStep : Step (last ps) (many 3 (45*(ps.length-bad ps)))
    (180*ps.length+180*(ps.length-bad ps)) := by
  induction ps with
  | nil => exact Step.empty
  | cons p ps ih =>
    have e := ((tailTwo p).manySteps 9).append ih
    have g : (p::ps).length-bad (p::ps)=(p.1==p.2).toNat+(ps.length-bad ps) := by
      have := (measure ps).1
      obtain ⟨a,b⟩ := p
      rw [List.length_cons,bad]
      cases a <;> cases b <;> simp <;> omega
    rw [copies,sum] at e
    rw [last,List.flatMap_cons,←last,g,List.length_cons,
      show 45*((p.1==p.2).toNat+(ps.length-bad ps))=
        5*(p.1==p.2).toNat*9+45*(ps.length-bad ps) by omega,
      show 180*(ps.length+1)+180*((p.1==p.2).toNat+(ps.length-bad ps))=
        (20+20*(p.1==p.2).toNat)*9+(180*ps.length+180*(ps.length-bad ps)) by omega]
    exact e

theorem thirdStep :
    send 0 (second ps)=⟨0,third ps⟩ := by
  have q := quietTwo (16*ps.length)
  rw [show 5*(16*ps.length)=80*ps.length by omega] at q
  have h := ((((firstStep ps).append q).append markTwo).append (lastStep ps)).run
  rw [List.append_nil,List.append_assoc (remain ps),sum] at h
  rw [third,depart,show 5*(1+9*(ps.length-bad ps))=5+45*(ps.length-bad ps) by omega]
  exact h

end Rule30.QueueVeto.Clash
