import Rule30.LampStopBank

/-!
The low register initially collects flags only for broadcast cells.
The second strip retains this global bit on broadcast and runs a
prefix scan otherwise. Each symbol contributes at most three flag
bits in total, split across the strips. No substitution payload,
padding or decision from a previous scan enters the installer.
-/
namespace Rule30.LampStop.Bank
open TrackSpool
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action advance)
open DoubleRelay.Bobbin Track
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {α : Type} (c : Controller α)

def idle : Action := ⟨false,fun _ => false⟩
def request (s : Sym α) : Action :=
  ⟨decide (Duo.label c s=.broadcast) && Duo.event c s,fun _ => false⟩
def argument (x : α) (q : Bool) :=
  match c.kind x with
  | .broadcast => q
  | .prefix => q ^^ c.flag x
  | _ => false
def reply : Sym α → Action
  | .cell b x =>
    ⟨decide (c.kind x≠.broadcast) && Duo.event c (.cell b x),
      fun q => Duo.carry c false (mark b (c.output (argument c x q) x))⟩
  | _ => idle

def first (w : List α) := (mark true w).map (request c)
def second (w : List α) := (mark true w).map (reply c)
def both (w : List α) := first c w++second c w
def keep (k : Kind) (g : Bool) (s : Q) : Q :=
  ⟨if k=.broadcast then g else s.lo,s.hi⟩

variable {v : List (Sym α)} {w : List α} {k : Kind} {b : Bool}

theorem neutral (q : Q) : advance idle q=q := by
  rcases q with ⟨l,h⟩;simp [advance,idle]

theorem markHead (b : Bool) (x : α) (xs : List α) :
    mark b (x::xs)=.cell b x::mark false xs := by cases xs <;> rfl

theorem firstSize (w : List α) : (first c w).length=w.length := by
  cases w <;> simp [first,mark]

theorem secondSize (w : List α) : (second c w).length=w.length := by
  cases w <;> simp [second,mark]

theorem short (w : List α) : (both c w).length=2*w.length := by
  rw [both,List.length_append,firstSize,secondSize];omega

theorem trim (h : Packed b w v) (q : Q) :
    scan q (v.map (request c))=scan q ((mark b w).map (request c)) ∧
    scan q (v.map (reply c))=scan q ((mark b w).map (reply c)) := by
  induction h generalizing q with
  | done => simp [mark,scan,request,Duo.event,advance,reply,neutral,idle]
  | guard _ ih | junk _ ih | shadow _ ih =>
    simp only [List.map_cons,scan,reply,neutral,idle]
    have z := (ih q).1
    simp only [request] at z ⊢
    simp only [Duo.event,Bool.and_false,advance,Bool.xor_false]
    exact ⟨z,(ih q).2⟩
  | cell _ ih =>
    rw [markHead,List.map_cons,List.map_cons,List.map_cons,List.map_cons,scan,scan,scan,scan]
    exact ⟨(ih _).1,(ih _).2⟩

theorem requestStep {s : Sym α} (d : Duo.Aligned c k (s::v)) (q : Q) :
    advance (request c s) q=
      ⟨if k=.broadcast then q.lo ^^ Duo.event c s else q.lo,q.hi⟩ := by
  cases s with
  | cell b x =>
    have e := d b x List.mem_cons_self
    cases k <;> simp [request,Duo.label,advance,e]
  | _ => simp [request,Duo.event,advance]

theorem requestRun (d : Duo.Aligned c k v) (q : Q) :
    scan q (v.map (request c))=keep k (Duo.carry c q.lo v) q := by
  induction v generalizing q with
  | nil => simp [scan,keep,Duo.carry]
  | cons s v ih =>
    rw [List.map_cons,scan,requestStep c d,ih (fun b x z => d b x (List.mem_cons_of_mem _ z))]
    cases k <;> simp [keep,Duo.carry]

variable (a : Alphabet α)

theorem reduced (x : α) (b : Bool) (m : Duo.Mode) (q : Bool) :
    Duo.carry c false (Duo.expandAt a c m q (.cell b x))=
      Duo.carry c false (mark b (c.output (signal c (Duo.lane m q) x) x)) := by
  cases e : c.output (signal c (Duo.lane m q) x) x <;>
    simp [Duo.expandAt,Track.expand,Track.parts,e,Duo.carry,Duo.carryAppend,Duo.ignore,Duo.event,mark]

theorem replyStep {s : Sym α} (d : Duo.Aligned c k (s::v)) (q : Q) (g : Bool) :
    advance (reply c s) (keep k g q)=keep k g (advance (Duo.action a c g s) q) := by
  cases s with
  | cell b x =>
    have e := d b x List.mem_cons_self
    simp only [reply,Duo.action,Duo.label,advance,reduced,keep]
    cases k <;> cases g <;> cases m : q.lo <;>
      simp [argument,e,Duo.lane,signal,m] <;> rfl
  | _ =>
    simp [reply,idle,Duo.action,advance,keep,Duo.event,Duo.expandAt,Track.expand,Track.parts,
      Duo.carry,Duo.carryAppend,Duo.ignore]

theorem replyRun (d : Duo.Aligned c k v) (q : Q) (g : Bool) :
    scan (keep k g q) (v.map (reply c))=keep k g (Duo.scan (Duo.action a c g) q v) := by
  induction v generalizing q with
  | nil => rfl
  | cons s v ih =>
    rw [List.map_cons,scan,replyStep c a d,
      ih (fun b x z => d b x (List.mem_cons_of_mem _ z)),Duo.scan]

theorem initial (g : Packed true w v) (e : Ready c w) :
    scan zero (first c w)=keep (Track.kind c w) (Duo.carry c false v) zero := by
  rw [first,←(trim c g zero).1,requestRun c (Duo.uniform g e.2.1)]
  rfl

theorem forced (g : Packed true w v) (e : Ready c w) (p : Bool) :
    scan (keep (Track.kind c w) p zero) (second c w)=
      keep (Track.kind c w) p (Duo.scan (Duo.action a c p) zero v) := by
  rw [second,←(trim c g _).2,replyRun c a (Duo.uniform g e.2.1)]

theorem flags (g : Packed true w v) (e : Ready c w) :
    scan zero (both c w)=
      ⟨Duo.carry c false v,Duo.carry c false (Duo.nextFrame a c (Duo.mode c w v) v)⟩ := by
  rw [both,join,initial c g e,forced c a g e,keep,Duo.low]
  have q := Duo.high a c (Duo.mode c w v) zero (v:=v) (Duo.uniform g e.2.1)
  rw [Duo.mode] at q
  simp only at q
  rw [q]
  simp [zero,Duo.mode,Duo.nextFrame]

end Rule30.LampStop.Bank
