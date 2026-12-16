import Rule30.MovingReelSpark

/-!
Generated residues of the threshold register are ordinary Bobbin
high commands, including their actual binary appends.
-/
namespace Rule30.MovingReel.Spark
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (lift digits decode)
open HiddenTile.Ivy.Fifo (Word)

def time (w : Word) (n i : Nat) := stamp (input w) (2+2*n+i)
def queue (w : Word) (n i : Nat) := read (input w) (time w n i)
def phaseAt (b : Bool) : Digit := if b then 1 else 0

variable {u : Word} {a r : Bool}

theorem sweep (h : a.toNat+u.count true=r.toNat) (v : Word) :
    turns (state (u++v) a true) (2*u.length)=state v r true := by
  induction u generalizing a with
  | nil =>
    simp only [List.count_nil,Nat.add_zero] at h
    have e : a=r := by cases a <;> cases r <;> simp [Bool.toNat] at *
    rw [e];rfl
  | cons b u ih =>
    rw [List.count_cons] at h
    have f : (a || b).toNat+u.count true=r.toNat ∧ (a && b)=false := by
      cases a <;> cases b <;> cases r <;> simp [Bool.toNat] at h ⊢ <;> omega
    rw [List.cons_append,List.length_cons,show 2*(u.length+1)=2+2*u.length by omega,
      turns.add,pair,f.2]
    exact ih f.1

theorem arrival (h : u.count true=r.toNat) (v : Word) :
    queue (u++v) u.length 0=state v r true := by
  rw [queue,time,Nat.add_zero,ForwardLoom.Bobbin.Fifo.exact,turns.add,install]
  exact sweep (by simpa using h) _

theorem issued (h : u.count true=r.toNat) (b : Bool) (v : Word) :
    queue (u++b::v) u.length 1=middle v r b true := by
  rw [queue,time,ForwardLoom.Bobbin.Fifo.exact,turns,turns.add,install,
    sweep (a:=false) (r:=r) (u:=u) (by simpa using h),issue]

theorem follow (h : u.count true=r.toNat) (b : Bool) (v : Word) :
    queue (u++b::v) u.length 2=state v (r || b) (!(r && b)) := by
  rw [queue,time,ForwardLoom.Bobbin.Fifo.exact,turns.add,turns.add,install,
    sweep (a:=false) (r:=r) (u:=u) (by simpa using h),pair,Bool.true_and]

theorem commands (h : u.count true=r.toNat) (b : Bool) (v : Word) :
    let w := u++b::v
    (∃x,Bead.At (input w) (time w u.length 0) (digit r) (phaseAt b) x) ∧
    put (phaseAt b) (digit r)=[value r b] ∧
    (∃y,Bead.At (input w) (time w u.length 1) (value r b) 0 y) ∧
    put 0 (value r b)=(if r && b then [] else [digit (r || b)]) := by
  let w := u++b::v
  have p := Bead.command (u:=input w) (t:=time w u.length 0)
    (q:=0) (x:=digits (left (b::v))) (r:=digit r)
    (z:=Duo.strong (digit r)++digits (right (b::v))) (arrival h _)
  have q := Bead.command (u:=input w) (t:=time w u.length 1)
    (q:=0) (x:=digits (lift (left v))) (r:=value r b)
    (z:=Duo.strong (value r b)++digits (lift (right v))) (issued h _ _)
  have e : (send 0 (digits (left (b::v)))).write=phaseAt b := by
    rw [left,digits,List.map_append,←digits,←digits,send.append,(decode _).1]
    cases b <;> rfl
  rw [e] at p
  rw [(decode _).1] at q
  exact ⟨⟨_,p⟩,by cases r <;> cases b <;> rfl,⟨_,q⟩,by cases r <;> cases b <;> rfl⟩

end Rule30.MovingReel.Spark
