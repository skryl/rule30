import Rule30.DoubleRelayBobbinTrackRetryRailSeekRun

/-! The receiver discovers its report blocks. These exactly match
the prescribed two-contact reports, including the startup region. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Double (simple)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "Q" => Queue.panel p
local notation "D" => Queue.Diagonal.date p
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "A" => Double.reg p simple F
local notation "T" => Sparse.Single.record p 0 w
local notation "M" => Double.measure p simple F
local notation "R" => memory p F

theorem correct (t : Nat) : report p F t ↔ Double.report p simple F t := by
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨n,rfl,y⟩ := (emitted p w k none).mp h
    exact ⟨n,rfl,(Double.online w (Double.available p) n).trans y.symm⟩
  rintro ⟨n,rfl,h⟩
  rw [Double.online w (Double.available p)] at h
  exact ⟨D (3*n+2),rfl,(online p w n).trans (congrArg some h)⟩

theorem bounded_rank (i : Nat) : i+4<D i := by
  have h := ((Q).e.bounds ((Q).i+i)).1
  have b := Queue.Diagonal.position p i
  change -(↑(D i):Int)=0-↑((Q).e.distance ((Q).i+i)) at b
  have : (Q).i=4 := rfl
  omega

theorem stored {k n : Nat} (a : beginAt p n≤k) (b : k≤D (3*n+2)) :
    (R k).value=T n ∧
      ((R k).pending=none ↔ k≤D (3*n+1)) := by
  obtain ⟨u,r,_⟩ := stage p w n
  by_cases y : k≤D (3*n+1)
  · rw [drift p w u a (by rw [head_rank];exact y)]
    exact ⟨rfl,iff_of_true rfl y⟩
  have v : R (D (3*n+1)+1)=⟨T n,some (M n (A n)).1⟩ := by rw [memory,r,first_hit]
  rw [drift p w v (by omega) (by rw [late_rank];exact b)]
  exact ⟨rfl,iff_of_false (by simp) y⟩

theorem compact {k n : Nat} (a : beginAt p n≤k) (b : k≤D (3*n+2)) :
    let t := (R k).value
    Sparse.Single.address t=n ∧ 2^(3*n)≤7*t+1 ∧ t<2^(3*n+3*(n*Sparse.largest p)) := by
  dsimp only
  rw [(stored p w a b).1]
  have v := Sparse.Single.size p 0 w n
  rw [Sparse.Single.learned] at v
  exact ⟨(unpack p w n).1,v⟩

theorem always {k : Nat} (l : 2≤k) : (R k).rank<k := by
  obtain ⟨n,a,b⟩ := cover p k
  obtain ⟨x,y⟩ := stored p w a b
  rw [Memory.rank,x,(unpack p w n).1]
  cases h : (R k).pending with
  | none =>
    have u : 3*n+1<k := by
      cases n with
      | zero => omega
      | succ n =>
        have := bounded_rank p (3*n+2)
        rw [beginAt] at a
        omega
    simpa [Memory.channel,h,index]
  | some z =>
    have u : 3*n+2<k := by
      have := bounded_rank p (3*n+1)
      rw [h] at y
      simp at y
      omega
    simpa [Memory.channel,h,index]

variable {m : Nat} (prog : Fin m → Two.Instr (Fin m)) (z : Two.Config (Fin m))
local notation "U" => Fixed.encoding.row (Fixed.input prog z)

theorem fixed (cut : Nat) :
    (∃t,cut≤t ∧ report Fixed.source (record Fixed.source U) t) ↔
      Halts (Two.step prog) (Two.stopped prog) z := by
  rw [←Double.fixed prog z cut]
  exact exists_congr (fun t => and_congr_right' (correct Fixed.source (Fixed.input prog z) t))

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
