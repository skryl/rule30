import Rule30.WatchFarCode

/-!
During the first ten three-tick passes of the twelve-cell
countdown a gate may use the single block just before the
payload. The remaining blocks protect arbitrary transmission
distances. The local coordinates here start at this last block.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse

open Watched (alarm)
open Watched.Control (plan probe Gap First)
open Watched.Control.Twelve

def depth (n : Nat) := 2*n+1
def blocks (n : Nat) := depth n+1
def site (n i : Nat) : Int := 1+↑(12*blocks n+i)

def lane (n k w : Nat) : Row :=
  launchBits (plan (commands k)++program (blocks n) probe) (pack (blocks n) w)

private theorem join (m k : Nat) : commands (m+k)=commands m++commands k := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,commands,List.replicate_succ,commands,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons 2) ih

theorem start (n x : Nat) :
    Cargo.runFrom (depth n) (depth n) x probe=lane n 10 (block x) := by
  have c : commands (10*(depth n+2))=commands 10++commands (10*blocks n) := by
    rw [show 10*(depth n+2)=10+10*blocks n by unfold blocks;omega,
      join]
  have e : plan (commands (10*(depth n+2)))=
      plan (commands 10)++plan (commands (10*blocks n)) := by rw [c];simp [plan]
  rw [Cargo.runFrom,Watched.Control.Twelve.start,lane,program,program,e,List.append_assoc,
    show pack (depth n+2) x=pack (blocks n) (block x) by exact combine (blocks n) 1 x]

theorem read (n k w i : Nat) : lane n k w (site n i)=w.testBit i := by
  rw [lane,site,launchBits,Watched.Control.right,←Nat.testBit_shiftRight,extract]

private theorem low {j d : Nat} (a : j<12*d) (x : Nat) :
    (pack d x).testBit j=(1992:Nat).testBit (j%12) := by
  have z : Watched.Match (pack d x >>> (12*(j/12))) 1992 12 :=
    Watched.Match.same (Watched.Control.Twelve.count d x (by omega))
  have e := z (j%12) (by omega)
  rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at e
  exact e

theorem edit (n k w i : Nat) :
    Watched.flip (lane n k w) (site n i)=lane n k (w ^^^ 2^i) := by
  funext j
  rw [Watched.flip]
  by_cases b : j≤0
  · obtain ⟨r,rfl⟩ : ∃ r : Nat,j= -↑r := ⟨(-j).toNat,by omega⟩
    rw [if_neg (by unfold site;omega),lane,lane,launchBits,launchBits,
      Watched.Control.left,Watched.Control.left]
  obtain ⟨r,rfl⟩ : ∃r : Nat,j=1+↑r := ⟨(j-1).toNat,by omega⟩
  by_cases a : r<12*blocks n
  · rw [if_neg (by unfold site;omega),lane,lane,launchBits,launchBits,
      Watched.Control.right,Watched.Control.right,low a,low a]
  obtain ⟨s,rfl⟩ : ∃ s : Nat,r=12*blocks n+s := ⟨r-12*blocks n,by omega⟩
  change (if site n s=site n i then !(lane n k w (site n s)) else lane n k w (site n s))=
    lane n k (w ^^^ 2^i) (site n s)
  rw [read,read,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i=s
  · subst i;simp
  rw [if_neg (by unfold site;omega)]
  simp [e]

theorem crossing (n k : Nat) {w t : Nat} (a : safe t w=true) :
    Gap (lane n (t+k) w) (3*t) (lane n k (go t w)) := by
  obtain ⟨u,v⟩ := through a (blocks n)
  rw [←permitted] at u
  have b := execute u (plan (commands k)++program (blocks n) probe)
  rw [time] at b
  have p : plan (commands (t+k))=plan (commands t)++plan (commands k) := by
    rw [join];simp [plan]
  rw [lane,lane,p,List.append_assoc,←v]
  exact b

theorem receive (n : Nat) {w : Nat} {q : Bool} (o : w.testBit 0=true)
    (s : Tag (move w) (!q)) :
    ∃ z, Watched.Control.Store.Held z q ∧
      Gap (lane n 0 w) (60*n+90) (Watched.Control.input probe z) := by
  have a := s.after (depth n)
  rw [show phase (!q) (depth n)=q by
    rw [phase,depth,decide_eq_true (show (2*n+1)%2=1 by omega)]
    cases q <;> rfl] at a
  have t : Tag (after w (blocks n)) q := a
  obtain ⟨u,v⟩ := equal t o probe
  rw [blocks,depth,show 30*(2*n+1+1)+30=60*n+90 by omega] at v
  exact ⟨_,u,v⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse
