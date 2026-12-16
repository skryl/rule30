import Rule30.DoubleRelayBobbinTrackQuietLeak

/-! The exact residue class. Once the initial tape has passed the
command port, the low k+2 clock digits are equivalent to its numeral
paired with the new bit. With fixed input width this identifies the
entire original tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

private theorem add_two {x y m : Nat} (u : 2≤m) :
    (x+2)%m=(y+2)%m ↔ x%m=y%m := by
  constructor
  · intro e
    have h := congrArg (fun a => (a+(m-2))%m) e
    dsimp only at h
    rwa [Nat.mod_add_mod,Nat.mod_add_mod,show x+2+(m-2)=x+m by omega,
      show y+2+(m-2)=y+m by omega,Nat.add_mod_right,Nat.add_mod_right] at h
  intro e
  rw [Nat.add_mod,e,←Nat.add_mod]

private theorem decompose (k t : Nat) :
    (t+2)%2^(k+2)=(t+2)%2^(k+1)+2^(k+1)*(!predict k t).toNat := by
  have d := Nat.mod_add_div ((t+2)%2^(k+2)) (2^(k+1))
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),show 2^(k+2)=2*2^(k+1) from Nat.pow_succ',
    Nat.mod_mul_left_div_self] at d
  rw [predict,Bool.not_not,Nat.testBit_to_div_mod,
    show (decide ((t+2)/2^(k+1)%2=1)).toNat=(t+2)/2^(k+1)%2 by
      by_cases l : (t+2)/2^(k+1)%2=1
      · rw [decide_eq_true l,l];rfl
      rw [decide_eq_false l,Bool.toNat_false];omega]
  rw [show 2^(k+2)=2*2^(k+1) from Nat.pow_succ']
  exact d.symm

variable {p q : CTS.Program} {u v : Word} {r s : Nat → Nat} {k j : Nat}

theorem same_phase (a : u.length≤k) (b : v.length≤k) :
    Relay.date p u r k%2^(k+2)=Relay.date q v s k%2^(k+2) ↔
      number u=number v ∧ (line p u k).headD false=(line q v k).headD false := by
  have h := generated p u r k a
  have g := generated q v s k b
  have l : 2≤2^(k+2) := Nat.le_trans (by omega : 2≤k+2) (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [←add_two l]
  constructor
  · intro d
    have z := congrArg (fun i => i%2^(k+1)) d
    dsimp only at z
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k+1≤k+2 by omega))] at z
    have e := congrArg (fun i => !i.testBit (k+1)) d
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show k+1<k+2 by omega),
      Bool.true_and] at e
    rw [←h.1,←g.1,initial,initial,z,←h.2,←g.2]
    exact ⟨rfl,e⟩
  rintro ⟨f,c⟩
  have d := (parts p u r k).2
  have e := (parts q v s k).2
  rw [f] at d
  rw [decompose,decompose,h.2,g.2,c]
  omega

theorem same_word (a : u.length≤k) (b : u.length=v.length)
    (d : Relay.date p u r k%2^(k+2)=Relay.date q v s k%2^(k+2)) : u=v :=
  Anchor.Station.injective b (((same_phase a (by omega)).mp d).1)

theorem rays (d : position k (Relay.date p u r k)=position j (Relay.date q v s j))
    (h : Relay.date p u r k=Relay.date q v s j) : k=j := by
  unfold position at d
  rcases Nat.lt_trichotomy k j with l|z|g
  · have := clock.decreasing (show k+1<j+1 by omega)
    omega
  · exact z
  have := clock.decreasing (show j+1<k+1 by omega)
  omega

theorem coordinate (a : u.length≤k) (b : v.length≤j)
    (d : position k (Relay.date p u r k)=position j (Relay.date q v s j))
    (h : Relay.date p u r k=Relay.date q v s j) :
    k=j ∧ number u=number v ∧ (line p u k).headD false=(line q v j).headD false := by
  obtain rfl := rays d h
  exact ⟨rfl,(same_phase (p:=p) (q:=q) (r:=r) (s:=s) a b).mp (by rw [h])⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Leak
