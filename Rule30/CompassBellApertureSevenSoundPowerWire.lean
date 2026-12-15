import Rule30.CompassBellApertureSevenSoundPowerLanguage

/-! The same finite encoding can be applied directly to the
literal source tape. No external data word is then needed. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue

def unpack : Nat → Bits → Bits
  | 0,_ => []
  | n+1,w => w[4]?.getD false::unpack n (w.drop 8)

def extract (v : Bits) := unpack (v.length/8-3) (v.drop 16)
def wire := Shell.encode (fun v => strip (extract v))

theorem recover (w : Bits) : unpack w.length (slots w++D)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change unpack (w.length+1) ((slot b++slots w)++D)=_
    rw [List.append_assoc,unpack,show 8=(slot b).length by cases b <;> rfl,
      List.drop_left,ih]
    cases b <;> rfl

theorem extracted (w : Bits) : extract (raw w)=w := by
  rw [extract,full,show length w.length/8-3=w.length by unfold length;omega]
  exact recover w

theorem literal (w : Bits) : wire.row (raw w)=code.row w := by
  simp only [wire,code,Shell.encoded,extracted]

theorem rawEqual {w v : Bits} (h : raw w=raw v) : w=v := by
  have g := congrArg extract h
  rwa [extracted,extracted] at g

theorem rankEqual {w v : Bits} (h : entry w=entry v) : w=v := by
  apply rawEqual
  apply (Fast.comparison 0 _ _).mp
  rw [←show entry w=Rotor.Front.Pair.Compass.Queue.launch 0 (raw w) from rfl,
    ←show entry v=Rotor.Front.Pair.Compass.Queue.launch 0 (raw v) from rfl,h]

theorem short (w : Bits) : entry w<2^(3*length w.length+1) := by
  have e := (Rotor.Front.Pair.Compass.Queue.range 0 (raw w)).2
  rw [limit,Nat.zero_add,full] at e
  rw [entry,Nat.pow_succ]
  have := Nat.two_pow_pos (3*length w.length);omega

private theorem congruence (n k : Nat) :
    stage n k%2^(3*length n+1)=2^(3*length n) := Fast.digit ..

private theorem reserveMod (n d : Nat) :
    target n d%2^(3*length n+1)=0 := by
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by unfold index commands;omega))

theorem aligned (w : Bits) : (entry w+age w)%2^(3*length w.length+1)=0 := by
  rw [arrival,date,←Nat.mod_add_mod,congruence,←congruence w.length (top (bracket w)),
    Nat.mod_add_mod]
  exact (congrArg (·%2^(3*length w.length+1)) (finalDate w.length (bracket w))).trans
    (reserveMod _ _)

theorem separate {w v : Bits} (u : w.length=v.length)
    (h : time w=time v ∨ firstLoss w=firstLoss v) : w=v := by
  have t : time w=time v := by
    rcases h with h|h
    · exact h
    have a := fits w
    have b := firstIdentity w
    rw [u] at a b
    have c := fits v
    have d := firstIdentity v
    omega
  rw [time,time,u] at t
  have e := Nat.eq_of_mul_eq_mul_left (positive _) t
  have a := aligned w
  have b := aligned v
  have c := short w
  rw [u,e,Nat.add_comm] at a
  rw [u] at c
  rw [Nat.add_comm] at b
  have g := Later.cancel (Nat.two_pow_pos _) (a.trans b.symm)
  rw [Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt (short v)] at g
  exact rankEqual g

end Rule30.Watched.Control.Seven.Edge.Sound.Population
