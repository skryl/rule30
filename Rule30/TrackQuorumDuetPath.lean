import Rule30.TrackQuorumDuetDates

/-! One absolute path, one ordinary site per tick. No active clock
or readout state enters the language of hits, which is just 11. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead (fits)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : CTS.Program} (f : Family p)

def tag (p : CTS.Program) (t : Nat) := name (t/(panel p).P)

def day (t : Nat) := ready f (tag p t) ∧ t=due f (tag p t)
instance (t : Nat) : Decidable (day f t) := by unfold day;infer_instance

def westProbe (z : Word) (u : Nat) : Int :=
  let w := f.tape (index z)
  westSite p w (delta p w (candidate z)) u

def site (u : Nat) :=
  if day f u then atEast f (index (tag p u)) u
  else if day f (u+1) then westProbe f (tag p (u+1)) u
  else (u:Int)+Queue.stop p+1

def sample (x : Row) (u : Nat) := run x u (site f u)
def hit (x : Row) (u : Nat) := sample f x u=true ∧ sample f x (u+1)=true

theorem spacing (p : CTS.Program) : 3≤(panel p).P := by
  have := (panel p).e.active
  change 3≤(panel p).e.period*2^4
  omega

theorem canonical (z : Word) (l : ready f z) :
    tag p (due f z)=z ∧ day f (due f z) := by
  have h : tag p (due f z)=z := by
    rw [tag,due,Nat.mul_div_cancel_left _ (show 0<(panel p).P from (panel p).e.positive _)]
    exact code f l
  exact ⟨h,by rw [day,h];exact ⟨l,rfl⟩⟩

theorem separated {u v : Nat} (a : day f u) (b : day f v) (l : u<v) : u+3≤v := by
  let s := strobe f (tag p u)
  let t := strobe f (tag p v)
  have j : u=(panel p).P*s := a.2
  have k : v=(panel p).P*t := b.2
  have d : s<t := Nat.lt_of_mul_lt_mul_left (show (panel p).P*s<(panel p).P*t by omega)
  have e := Nat.mul_le_mul_left (panel p).P (show s+1≤t from d)
  rw [Nat.mul_succ] at e
  have := spacing p
  omega

theorem high (j u : Nat) (h : sample f (row p (f.tape j)) u=true) : day f u ∨ day f (u+1) := by
  by_cases a : day f u
  · exact .inl a
  by_cases b : day f (u+1)
  · exact .inr b
  rw [sample,site,if_neg a,if_neg b,row,TrackLyric.West.clear] at h
  contradiction

theorem pair (j u : Nat) (d : day f (u+1)) :
    hit f (row p (f.tape j)) u ↔
      index (tag p (u+1))=j ∧ fits (CTS.initial p (f.tape j)) (candidate (tag p (u+1))) := by
  have n : ¬day f u := by intro e;have := separated f e d (by omega);omega
  rw [hit,sample,sample,site,if_neg n,if_pos d,site,if_pos d]
  have h := selector f (index (tag p (u+1))) j _ u (candidate (tag p (u+1)))
    (factor f d.1)
  change _ ∧ run _ (due f (tag p (u+1))) (atEast _ _ (due f (tag p (u+1))))=true ↔ _ at h
  rwa [←d.2] at h

theorem report (j u : Nat) :
    hit f (row p (f.tape j)) u ↔
      day f (u+1) ∧ index (tag p (u+1))=j ∧
        fits (CTS.initial p (f.tape j)) (candidate (tag p (u+1))) := by
  constructor
  · intro h
    have d : day f (u+1) := by
      rcases high f j _ h.1 with a|a
      · rcases high f j _ h.2 with b|b
        · exact b
        have := separated f a b (by omega)
        omega
      exact a
    exact ⟨d,(pair f j u d).mp h⟩
  exact fun h => (pair f j u h.1).mpr h.2

end Rule30.TrackQuorum.Duet
