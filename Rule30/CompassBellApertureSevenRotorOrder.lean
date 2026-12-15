import Rule30.CompassBellApertureSevenRotorControl

/-!
All single-site opportunities coexist on one unmodified run. They
correspond to distinct generated binary source instructions in
strictly increasing order.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Octo (State)

def key (N n : Nat) := 15*(N-6-n)+18
def index (N : Nat) (i : State) (t : Nat → Nat) (n : Nat) :=
  Anchor.index (size N 1) (N+2) t (visit i n) (key N n-1) true

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def Opportunity (a : Anchor.Configuration) (j : Nat) (y : Bool) :=
  let c := iterateSource CTS.next a j
  let v := Anchor.redirect c (ScanHead.address 0 (Scan.binary false false))
  a.tape.length≤j ∧ Anchor.Fires 0 (Scan.binary true false) c ∧
    (∀ l≤j,¬Anchor.table.Mark (iterateSource CTS.next a l)) ∧
    (Anchor.reports v ↔ y=true) ∧ (y=false → Anchor.alive v)

variable {N k n : Nat} {t : Nat → Nat} {g : Gate} {i : State}

theorem early (i : State) (u : n+11≤N) : visit i n<106+70*N := by
  have := (bounds i).2.1
  unfold visit;omega


theorem proofOf {a c : Anchor.Configuration} {j : Nat} {y : Bool}
    (e : Anchor.table.Clear a j c) (u : a.tape.length≤j)
    (f : Anchor.Fires 0 (Scan.binary true false) c)
    (z : Anchor.reports (Anchor.redirect c (ScanHead.address 0 (Scan.binary false false))) ↔ y=true)
    (l : y=false → Anchor.alive (Anchor.redirect c (ScanHead.address 0 (Scan.binary false false)))) :
    Opportunity a j y := by
  have v : iterateSource CTS.next a j=c := e.arrive 0
  dsimp only [Opportunity]
  rw [v]
  refine ⟨u,f,?_,z,l⟩
  intro m h
  by_cases k : m=j
  · rw [k,v];exact unmarked f
  exact e.avoid (by omega)

theorem available
    (h : Anchor.Timeline (initial N 1 g i) (size N 1) (N+2) (106+70*N) t)
    (v : n+11≤N) :
    let j := index N i t n
    t (visit i n)≤j ∧ j<t (visit i n+1) ∧ Opportunity (source N 1 g i) j (tie g i) := by
  have l := early i v
  have a : 1<key N n := by unfold key;omega
  have b : key N n≤15*(N+2)+visit i n := by unfold key;omega
  obtain ⟨_,x,r,p,_⟩ := h _ l
  have w := h.read (d:=visit i n) (by unfold visit;omega) l (key N n-1)
    (by omega) (by unfold Anchor.width;omega)
  have q : (↑(key N n):Int)=point N n := by unfold key point site;omega
  have z : run (initial N 1 g i) (visit i n) (key N n)=true := by
    rw [q];exact (single g i v).2.1
  dsimp only at w
  rw [show (1+↑(key N n-1:Nat):Int)=↑(key N n) by omega,z] at w
  have m := Anchor.atFrame (supported N 1 g i) r a b
  dsimp only at m
  rw [z] at m
  obtain ⟨c,e,f,u,o⟩ := m
  have h0 : Anchor.table.Clear (source N 1 g i) (index N i t n) c := by
    rw [index,Anchor.index,show visit i n+size N 1+1+(key N n-1)=visit i n+size N 1+key N n by omega]
    exact p.add e
  have phase : Edge.phase (visit i n)=Edge.phase 0 := Fin.ext (by
    have := (bounds i).2.2;simp only [Edge.phase,visit];omega)
  have d : ScanHead.address (visit i n) (Scan.binary (!true) false)=
      ScanHead.address 0 (Scan.binary false false) := by
    rw [ScanHead.address,ScanHead.symbol,phase];rfl
  have h2 := (single g i v).2.2
  rw [d,q] at o u
  have j : Anchor.Fires 0 (Scan.binary true false) c := by
    simpa only [Anchor.Fires,ScanHead.address,ScanHead.symbol,phase] using f
  refine ⟨w.1,w.2.1,proofOf h0 w.2.2.1 j (u.trans (Anchor.answer h2)) ?_⟩
  intro y
  rw [y] at h2
  exact o h2

theorem ordered (i : State) (g : Gate) (u : 9≤N) :
    ∃ j : Nat → Nat,
      (∀ n,n+11≤N → Opportunity (source N 1 g i) (j n) (tie g i)) ∧
      (∀ n m,n<m → m+11≤N → j n<j m) := by
  have q (d : Nat) (e : d<106+70*N) : ¬alarm.fires (run (initial N 1 g i) d) := by
    have b := defaultResult g i u
    rw [Result] at b
    split at b
    · exact b.2 d e
    exact fun z => b ⟨d,z⟩
  obtain ⟨t,_,h,_,_⟩ := Anchor.timeline (supported N 1 g i) (106+70*N) q
  refine ⟨index N i t,fun _ l => (available h l).2.2,?_⟩
  intro n m p l
  exact Nat.lt_of_lt_of_le (available (n:=n) h (by omega)).2.1
    (Nat.le_trans (h.mono (show visit i n+1≤visit i m by unfold visit;omega)
      (Nat.le_of_lt (early i l))) (available h l).1)

theorem joint (g : Gate) (a b c : Bool) (u : 11≤N) :
    let i := Octo.index a b c
    let s := (install N 1 g).row [a,b,c]
    let w := source N 1 g i
    Result s (below g) (106+70*N) ∧
    (Anchor.reports w ↔ below g=true) ∧ (below g=false → Anchor.alive w) ∧
    ∃ j : Nat → Nat,
      (∀ n,n+11≤N →
        (∀ m<visit i n,¬alarm.fires (run s m)) ∧ run s (visit i n) (point N n)=true ∧
        Result (intervene N n i s) (tie g i) (106+70*N-visit i n) ∧
        Opportunity w (j n) (tie g i)) ∧
      (∀ n m,n<m → m+11≤N → j n<j m) := by
  have v : 9≤N := by omega
  obtain ⟨j,h,t⟩ := ordered (Octo.index a b c) g v
  rw [wired]
  refine ⟨defaultResult g _ v,(defaultSource g _ v).1,(defaultSource g _ v).2,j,?_,t⟩
  intro n l
  obtain ⟨w,x,y⟩ := single g (Octo.index a b c) l
  exact ⟨w,x,y,h n l⟩

end Rule30.Watched.Control.Seven.Edge.Rotor
