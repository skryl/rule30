import Rule30.CompassBellApertureSeven

/-!
Three cells request or suppress an exit on each regenerated word.
A rejected request returns the entire entrance condition after seven
ticks. An accepted request gives the first 01 exactly 21 ticks later.
-/
namespace Rule30.Watched.Control.Seven

def Ready (x : Nat) := x%2^11=226
def request (x : Nat) := x.testBit 12 || x.testBit 13
def veto (x : Nat) := x.testBit 11
def accept (x : Nat) := request x && !veto x

theorem sites (x : Nat) :
    veto x=row x 12 ∧ request x=(row x 13 || row x 14) := by
  rw [veto,request,row,←right 0 x 11,←right 0 x 12,←right 0 x 13]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

private theorem branch : ∀ k : Fin 128,
    let x := 226+2048*k.val
    if accept x then update x%256=162 else Ready (update x) := by
  unfold Ready
  decide +kernel

private theorem pending : ∀ k : Fin 32, update (162+256*k.val)%64=2 := by
  decide +kernel

private theorem last : ∀ k : Fin 4, update (2+64*k.val)%2=1 := by decide +kernel

variable {x : Nat}

theorem Ready.low (h : Ready x) : x.testBit 0=false := Match.same h 0 (by decide)

theorem Ready.transition (h : Ready x) :
    if accept x then update x%256=162 else Ready (update x) := by
  have a := branch ⟨(x/2048)%128,by omega⟩
  let y := x%2^18
  have r : 226+2048*(x/2048%128)=y := by unfold Ready at h; unfold y;omega
  have e : accept x=accept y := by
    rw [accept,accept,request,request,veto,veto,initial x 18 12 (by decide),
      initial x 18 13 (by decide), initial x 18 11 (by decide)]
  have p : update x%2^11=update y%2^11 := clipped x 11
  dsimp only at a
  rw [r] at a
  rw [e]
  cases b : accept y <;> rw [b] at a
  · exact p.trans a
  exact (show update x%256=update y%256 by omega).trans a

theorem finish (h : x%256=162) : First (row x) 14 := by
  have p := pending ⟨x/256%32,by omega⟩
  change update (162+256*(x/256%32))%64=2 at p
  rw [show 162+256*(x/256%32)=x%2^(6+7) by omega,←clipped x 6] at p
  have q := last ⟨update x/64%4,by omega⟩
  change update (2+64*(update x/64%4))%2=1 at q
  rw [show 2+64*(update x/64%4)=update x%2^(1+7) by omega,←clipped (update x) 1] at q
  have a : x.testBit 0=false := Match.same (n:=8) h 0 (by decide)
  have b : (update x).testBit 0=false := Match.same (n:=6) p 0 (by decide)
  have c : (update (update x)).testBit 0=true := Match.same (n:=1) q 0 (by decide)
  exact ((pulse a).trans (pulse b)).report ((gate _).mpr c)

theorem miss (h : Ready x) (v : accept x=false) :
    Ready (update x) ∧ Gap (row x) 7 (row (update x)) := by
  have a := h.transition
  rw [v] at a
  exact ⟨a,pulse h.low⟩

theorem hit (h : Ready x) (v : accept x=true) : First (row x) 21 := by
  have a := h.transition
  rw [v] at a
  exact (pulse h.low).completes (n:=14) (finish a)

abbrev Closed := {x : Nat // Ready x}

def cycle (c : Closed) : Closed :=
  if h : accept c.val=true then c else ⟨update c.val,(miss c.property (by simp [h])).1⟩

def done (c : Closed) := accept c.val=true

def model : Simulation cycle done alarm where
  Rel c s := s=row c.val
  finish := by rintro c _ rfl a;exact ⟨_,(hit c.property a).1⟩
  advance := by
    rintro c _ rfl a
    have h : accept c.val=false := by unfold done at a;simp [a]
    have g := (miss c.property h).2
    refine ⟨7,by decide,?_,g.silent⟩
    unfold done at a;rw [cycle,dif_neg a];exact g.eq

theorem exact_alarm (h : Ready x) :
    alarm.eventually (row x) ↔ Halts update (fun w => accept w=true) x := by
  constructor
  · rintro ⟨t,a⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      cases b : accept x with
      | true => exact ⟨0,b⟩
      | false =>
        obtain ⟨e,g⟩ := miss h b
        have l : 7≤t := Nat.le_of_not_gt fun i => g.silent t i a
        have r : alarm.fires (run (row (update x)) (t-7)) := by
          rw [←g.eq,←run_add,Nat.add_sub_of_le l];exact a
        obtain ⟨k,c⟩ := ih _ (by omega) e r
        exact ⟨k+1,c⟩
  rintro ⟨n,a⟩
  induction n generalizing x with
  | zero => exact ⟨_,(hit h a).1⟩
  | succ n ih =>
    cases b : accept x with
    | true => exact ⟨_,(hit h b).1⟩
    | false =>
      obtain ⟨e,g⟩ := miss h b
      exact g.eventual.mpr (ih e a)

theorem exact_time (h : Ready x) (k : Nat)
    (misses : ∀ j<k, accept (iterateSource update x j)=false)
    (takes : accept (iterateSource update x k)=true) :
    First (row x) (7*k+21) := by
  induction k generalizing x with
  | zero => exact hit h takes
  | succ k ih =>
    obtain ⟨e,g⟩ := miss h (misses 0 (by omega))
    rw [show 7*(k+1)+21=7+(7*k+21) by omega]
    exact g.completes (ih e (fun j l => misses (j+1) (by omega)) takes)

end Rule30.Watched.Control.Seven
