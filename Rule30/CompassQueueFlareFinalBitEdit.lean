import Rule30.CompassQueueFlareFinalBitLoop

/-!
Disturb only the last bit of the fresh pair, before either bit
has become the head. Track the two pending symbols through to
the singleton, then the first low doublet on the entire column.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
open Column
open Center.Reverse (word)
open Bell.Crest.Scan.Relay (Contact)
open Cut.Double (testAt)
set_option Elab.async false

def writeAt (k : Nat) := stamp (6*k+4)
def edit (d k : Nat) := Copy.flip (run (board d true) (writeAt k)) 12
def sample (d k t : Nat) :=
  if t<writeAt k then run (board d true) t 2 else run (edit d k) (t-writeAt k) 2

def replace (s : CTS.Config program) : CTS.Config program := ⟨s.phase,s.tape.set 2 false⟩

variable {d k t : Nat} {a : Int}

theorem times (k : Nat) :
    writeAt k=592+572*k ∧
    stamp (6*k+3)+2=writeAt k ∧
    stamp (6*k+5)=writeAt k+3 ∧
    stamp (6*k+6)=writeAt k+4 ∧
    testAt (k+1)=writeAt k+4 ∧
    stamp (6*k+7)=writeAt k+19 ∧ pulse (k+1)=writeAt k+19 := by
  rw [writeAt,schedule _ _ (by decide),schedule _ _ (by decide),schedule _ _ (by decide),
    show 6*k+7=6*(k+1)+1 by omega,sync,show 6*k+6=6*(k+1) by omega,tick,
    show delay 3=590 by decide,show delay 4=592 by decide,show delay 5=595 by decide]
  unfold pulse testAt
  omega

theorem only (d k : Nat) (j : Int) :
    edit d k j≠run (board d true) (writeAt k) j ↔ j=12 := by
  rw [edit,Copy.flip];split <;> simp_all

theorem prior (d k t : Nat) (h : t≤writeAt k) : sample d k t=run (board d true) t 2 := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · simp [sample,run,edit,Copy.flip]
  rw [sample,if_pos l]

def alteredWall := Copy.flip (wall 592) 12

theorem localRun (d k t : Nat) (h : a+↑t<123) :
    run (edit d k) t a=run alteredWall t a := by
  induction t generalizing a with
  | zero =>
    rw [run,run,edit,alteredWall,Copy.flip,Copy.flip]
    rw [writeAt,baseline _ _ _ (by decide) (by omega)]
    rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (by omega),ih (by omega),ih (by omega)]

private theorem localRead (d k t n : Nat) (h : 10+n+t≤123) :
    read (run (edit d k) t) n=read (run alteredWall t) n := by
  unfold read
  congr 1
  funext i
  exact localRun _ _ _ (by omega)

theorem emitted (d k : Nat) :
    read (run (board d true) (writeAt k)) 3=[true,false,true] ∧
    read (edit d k) 3=[true,false,false] ∧
    read (run (edit d k) 3) 2=[false,false] ∧
    read (run (edit d k) 4) 1=[false] := by
  have q := (cycleWordsAt d k)
  refine ⟨q,?_,?_,?_⟩
  · rw [show edit d k=run (edit d k) 0 from rfl,localRead _ _ _ _ (by decide)];decide +kernel
  · rw [localRead _ _ _ _ (by decide)];decide +kernel
  rw [localRead _ _ _ _ (by decide)];decide +kernel
where
  cycleWordsAt (d k : Nat) : read (run (board d true) (writeAt k)) 3=[true,false,true] := by
    have a : read (run (board d true) (writeAt k)) 3=read (wall (delay 4)) 3 := by
      unfold read
      congr 1
      funext i
      exact baseline _ _ _ (by decide) (by omega)
    rw [a];decide +kernel

theorem reached (d k : Nat) : Contact (run (edit d k) 2) false := by
  constructor
  · intro j l
    have e : Base (edit d k) 12 (50-2*39) := by
      intro i u
      rw [edit,Copy.flip,if_neg (by omega),background _ _ (by omega),wall]
      exact same (by have := (times k).1;omega)
    rw [Cut.baseRun e _ _ (by omega)]
    exact same (by omega)
  rw [word,word,word,word,word,localRun _ _ _ (by decide),localRun _ _ _ (by decide),
    localRun _ _ _ (by decide),localRun _ _ _ (by decide)]
  decide +kernel

theorem forced (d k : Nat) : Wave (run (edit d k) 2) (site 0) 0 := by
  have h := reached d k
  rw [Wave,show center (site 0) 0=9 by decide]
  refine ⟨h.1,?_⟩
  have s : ∀ i : Fin 32,i.val%16=0 → (flight 0).testBit i.val=true := by decide +kernel
  exact s ⟨word _ 9 5,Center.Reverse.short ..⟩ ((Center.Reverse.crop _ 9 4).trans h.2)

theorem approach (d k t : Nat) (h : writeAt k+2≤t) :
    Wave (run (edit d k) (t-writeAt k)) (site 0) (t-(writeAt k+2)) := by
  have e := (forced d k).run (t-(writeAt k+2))
  rwa [←run_add,show 2+(t-(writeAt k+2))=t-writeAt k by omega,Nat.zero_add] at e

theorem spectrum (d k : Nat) :
    let T := pulse (k+1)
    (∀ t<T,sample d k t=Heartbeat.high 0 t) ∧
    sample d k (T-1)=false ∧ sample d k T=false ∧ Heartbeat.high 0 T=true := by
  have g := (times k).2.2.2.2.2.2
  have p := Heartbeat.phase 0 (2+52*(k+1))
  have e : 11*(2+52*(k+1))+flightTime 0-2=pulse (k+1)-1 := by unfold flightTime pulse testAt;omega
  have f : 11*(2+52*(k+1))+flightTime 0-1=pulse (k+1) := by unfold flightTime pulse testAt;omega
  rw [e,f] at p
  have a : sample d k (pulse (k+1)-1)=false := by
    rw [sample,if_neg (by omega)]
    exact Column.contact (approach d k _ (by omega)) (.inl (by unfold flightTime;omega))
  refine ⟨?_,a,?_,p.2⟩
  · intro t l
    by_cases u : t≤writeAt k
    · rw [prior _ _ _ u,intact]
    by_cases b : t=writeAt k+1
    · rw [b,sample,if_neg (by omega),Nat.add_sub_cancel_left,localRun _ _ _ (by decide),
        ←intact d,background _ _ (by decide),periodic (v:=593) (by have := (times k).1;omega)]
      decide +kernel
    by_cases z : t=pulse (k+1)-1
    · rw [z,a,p.1]
    rw [sample,if_neg (by omega),incoming (approach _ _ _ (by omega)) (by unfold flightTime;omega)]
    unfold Heartbeat.high idle
    exact same (by have := (times k).1;unfold Column.offset;omega)
  rw [sample,if_neg (by omega)]
  exact Column.contact (approach d k _ (by omega)) (.inr (by unfold flightTime;omega))

theorem firstPair (d k : Nat) :
    let T := stamp (6*k+7)
    sample d k (T-1)=false ∧ sample d k T=false ∧
    ∀ i<T-1, ¬(sample d k i=false ∧ sample d k (i+1)=false) := by
  have p := spectrum d k
  rw [show 6*k+7=6*(k+1)+1 by omega,sync]
  refine ⟨p.2.1,p.2.2.1,?_⟩
  intro t l h
  have a := h.1
  have b := h.2
  rw [p.1 _ (by omega),←intact d] at a
  rw [p.1 _ (by omega),←intact d] at b
  exact (negative d).1 ((equivalence (armed ..)).mp ⟨t,a,b⟩)

theorem pending (h : rounds d≤k) :
    let w := input d true
    let n := 6*k+4
    let s := replace (state w n)
    let x := edit d k
    (state w n).tape=[true,false,true] ∧
    writes w n=writes w (6*k+3)++[false,true] ∧
    (∀ i<3,(iterateSource CTS.next s i).tape≠[] ∧
      visible (run x (stamp (n+i)-stamp n)) (iterateSource CTS.next s i).tape) ∧
    CTS.halted (iterateSource CTS.next s 3) ∧
    (∀ t<stamp (n+3), sample d k t=run (board d true) t 2) ∧
    sample d k (stamp (n+3))=false ∧ run (board d true) (stamp (n+3)) 2=true := by
  have p := spectrum d k
  obtain ⟨_,_,u,v,_,_,_⟩ := times k
  have a := (output h).2.1
  have c := emitted d k
  dsimp only
  rw [advance (live h),show 6*k+4+3=6*(k+1)+1 by omega,sync]
  refine ⟨rfl,a,?_,rfl,fun t l => (p.1 t l).trans (intact d t).symm,
    p.2.2.1,(intact d _).trans p.2.2.2⟩
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · rw [Nat.add_zero,Nat.sub_self];exact ⟨by decide,c.2.1⟩
  · rw [show 6*k+4+1=6*k+5 by omega,u,show stamp (6*k+4)=writeAt k from rfl,
      Nat.add_sub_cancel_left]
    exact ⟨by decide,c.2.2.1⟩
  rw [show 6*k+4+2=6*k+6 by omega,v,show stamp (6*k+4)=writeAt k from rfl,
    Nat.add_sub_cancel_left]
  exact ⟨by decide,c.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
