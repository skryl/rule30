import Rule30.TagRelayApexShuttleVeto

/-! Two ordinary Rule 30 futures from rows differing at one cell.
The inline X residue survives both versions. The new W or X in front
determines whether the subsequent FIFO ever drains. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle.Load
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def original (x : Row) (r m : Nat) := run x (Retry.tick (mark r m))
def changed (x : Row) (r m : Nat) := replace (original x r m) false
def delay (l : Nat) := 101928+541959*l

theorem restarted (x : Row) (r m t : Nat) :
    Lamp.trace x (clearAt (mark r m)) (Retry.tick (mark r m)+t)=
      run (changed x r m) t := by
  let n := mark r m
  have z : ∀j,Retry.tick n<Retry.tick j → clearAt n j=none := by
    intro j h
    exact if_neg (by unfold Retry.tick at h;omega)
  have a : Serial.frame x (clearAt n) n=run x (541959*n) := by
    rw [←Serial.raw]
    exact Lamp.Imprint.agree _ _ _ _ fun j l => if_neg (by omega)
  rw [Lamp.later _ _ _ z,←Nat.add_zero (Retry.tick n),Lamp.suffix _ _ _ _ (by decide),
    run,a,Serial.applyAt,clearAt,if_pos rfl]
  change run (write (run x _) false) t=_
  rw [write,←run_add]
  rfl

theorem aligned (l m r : Nat) :
    Retry.tick (mark r m)+delay l=541959*(records r m l).length := by
  rw [tail_length,Retry.tick,delay]
  omega

variable {x : Row} {l m r : Nat}

theorem single (g : Prepared (jobs (records r m l)) x waiting) (j : Int) :
    changed x r m j≠original x r m j ↔ j=42512 := by
  by_cases a : j=42512
  · subst j
    simp [changed,original,replace,charged g]
  simp [changed,replace,a]

theorem issued (g : Prepared (jobs (records r m l)) x waiting) (a : second r=1) :
    fifo 0 (Spool.read (run (changed x r m) (delay l)))=pair false false := by
  have z := Spool.read_phase (resume g (clearAt (mark r m)) (records r m l).length)
  rw [←restarted,aligned,←Nat.add_zero (541959*(records r m l).length),
    Lamp.before _ _ _ _ (by decide),run,z]
  change fifo 0 (override _ _ _)=_
  rw [replaced _ _ _ a]
  rfl

theorem pending (g : Prepared (jobs (records r m l)) x waiting) (h : Fits l m r) :
    fifo 0 (Spool.read (run (original x r m) (delay l)))=output m r := by
  rw [original,←run_add,aligned,observe g]
  exact (loaded h).2

theorem saved (g : Prepared (jobs (records r m l)) x waiting) (a : second r=1) (t : Nat) :
    ¬Stamp.detector.fires (run (changed x r m) t) := by
  rw [←restarted,Register.detect (installed g)]
  rintro ⟨n,_,e⟩
  exact immune l m r a n e

theorem drains (g : Prepared (jobs (records r m l)) x waiting) (h : Fits l m r)
    (a : second r=1) (b : first (mark r m)=4) (t : Nat) :
    Stamp.detector.fires (run (original x r m) t) ↔ ∃n,t=delay l+541959*(10+n) := by
  have d (n : Nat) : (pops (output m r) n).ones=[] ↔ 10≤n := by
    have e := Shuttle.exhausted false false n
    have q : controls false false=Serial.quiet := by
      funext j;simp [controls,Serial.quiet]
    rw [result,q,ordinary (admitted false),and_iff_right rfl] at e
    rw [output,a,show first (r+1+m)=4 from b]
    exact e
  rw [original,←run_add,all_ticks g h]
  have u := aligned l m r
  constructor
  · rintro ⟨n,z,s⟩
    rw [d] at s
    exact ⟨n-10,by omega⟩
  rintro ⟨n,rfl⟩
  exact ⟨10+n,by omega,(d _).mpr (by omega)⟩

/-- Independent unbounded delays before the stored X reaches the
choice, and after that choice before the first unedited report. -/
theorem family (i j k : Nat) :
    let l := 2+5*i
    let m := 2+5*j
    let r := 5*k
    let y := board (records l m r)
    (∀s,s≤m → run y (541959*mark r s) 5=false) ∧
    (∀p,changed y r m p≠original y r m p ↔ p=42512) ∧
    fifo 0 (Spool.read (run (original y r m) (delay l)))=⟨0,[4,1]⟩ ∧
    fifo 0 (Spool.read (run (changed y r m) (delay l)))=⟨0,[1,1]⟩ ∧
    (∀t,Stamp.detector.fires (run (original y r m) t) ↔ ∃n,t=delay l+541959*(10+n)) ∧
    (∀t,¬Stamp.detector.fires (run (changed y r m) t)) := by
  let l := 2+5*i
  let m := 2+5*j
  let r := 5*k
  have a : second r=1 := by
    rw [second,show ForwardLoom.Bobbin.Fifo.phase r=0 by
      apply Fin.ext;change (5*k)%5=0;omega]
    rfl
  have b : first (r+1+m)=4 := by
    rw [first,show ForwardLoom.Bobbin.Fifo.phase (r+1+m)=3 by
      apply Fin.ext;change (5*k+1+(2+5*j))%5=3;omega]
    rfl
  have h : Fits l m r := by
    refine ⟨?_,Or.inr (Or.inr b),Or.inl a⟩
    apply Fin.ext
    change (2+5*i+(2+5*j)+5*k)%5=4
    omega
  have g := prepared (records l m r)
  rw [reverse] at g
  exact ⟨fun s u => (retained g s u).trans (by rw [a];rfl),single g,
    (pending g h).trans (by rw [output,a,b]),issued g a,drains g h a b,saved g a⟩

end Rule30.TagRelay.Apex.Pin.Shuttle.Load
