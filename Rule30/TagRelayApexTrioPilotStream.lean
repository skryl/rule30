import Rule30.TagRelayApexTrioPilot
import Rule30.TagRelayApexBeaconLongRun

/-! Flatten an arbitrary sequence of tables to an infinite tape of
three symbols. The fixed offsets in the pilot separate the inputs to
the whole tables from intermediate registers used during compilation. -/
namespace Rule30.TagRelay.Apex.Trio.Pilot
open HiddenTile.Holly.Home.Sixteen (Nibble)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
set_option Elab.async false

abbrev Source := Nat → Table

def state (f : Source) (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => f n (state f i n)

def tape (f : Source) (t : Nat) : Letter := (block (f (t/867)))[t%867]!
def program (f : Source) : Stream.Program := fun t => command (tape f t)
def micro (f : Source) (i : Nibble) (t : Nat) := Stream.state (program f) i t

private def read (f : Source) (d k : Nat) := (List.range k).map (fun u => tape f (d+u))

private theorem advance (f : Source) (i : Nibble) (d k : Nat) :
    micro f i (d+k)=act (read f d k) (micro f i d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : read f d (k+1)=read f d k++[tape f (d+k)] := by
      simp [read,List.range_succ]
    rw [a,act_append,←ih]
    change (command (tape f (d+k))).state (micro f i (d+k))=next _ _
    exact next_eq _ _

private theorem extract (f : Source) (n d k : Nat) (h : d+k≤867) :
    read f (867*n+d) k=slice (block (f n)) d k := by
  apply List.ext_getElem
  · simp only [read,List.length_map,List.length_range,slice,List.length_take,List.length_drop,
      length_block]
    omega
  intro j a b
  simp only [read,List.length_map,List.length_range] at a
  simp only [read,List.getElem_map,List.getElem_range,slice,List.getElem_take,List.getElem_drop]
  change tape f (867*n+d+j)=_
  rw [tape,show (867*n+d+j)/867=n by omega,show (867*n+d+j)%867=d+j by omega]
  exact getElem!_pos _ _ _

theorem boundary (f : Source) (i : Nibble) (n : Nat) :
    micro f i (867*n)=state f i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,advance,ih,←Nat.add_zero (867*n),extract f n 0 867 (by decide)]
    rw [slice,List.drop_zero,List.take_of_length_le (by rw [length_block];omega),evaluate,state]

theorem clock (f : Source) (n : Nat) : Stream.clock (program f) n=26612*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stream.clock,ih,program,cost,Nat.mul_succ]

theorem tile_read (f : Source) (i : Nibble) (n j d k : Nat) (b : j<17) (l : d+k≤51) :
    micro f i (867*n+51*j+d+k)=
      act (slice (slice (block (f n)) (51*j) 51) d k) (micro f i (867*n+51*j+d)) := by
  rw [advance,nested _ _ l]
  rw [Nat.add_assoc (867*n),extract _ _ _ _ (by omega)]

theorem lead_read (f : Source) (i : Nibble) (n d k : Nat) (l : d+k≤51) :
    micro f i (867*n+d+k)=act (slice lead d k) (micro f i (867*n+d)) := by
  rw [advance,extract _ _ _ _ (by omega),block,left _ _ (by rw [length_lead];omega)]

private theorem double_at (f : Source) (i : Nibble) (t : Nat)
    (h : micro f i t=5) (a : micro f i (t+6)=5) (b : micro f i (t+14)=5)
    (l : t%51≤37) : t%867=14 ∨ t%867=28 := by
  let n := t/867
  let j := t%867/51
  let d := t%51
  have jh : j<17 := by unfold j;omega
  have dh : d≤37 := l
  have e : 867*n+51*j+d=t := by unfold n j d;omega
  let p := slice (block (f n)) (51*j) 51
  have six : micro f i (t+6)=act (slice p d 6) (micro f i t) := by
    have v := tile_read f i n j d 6 jh (by omega)
    rwa [e] at v
  have eight : micro f i (t+14)=act (slice p (d+6) 8) (micro f i (t+6)) := by
    have v := tile_read f i n j (d+6) 8 jh (by omega)
    rwa [show 867*n+51*j+(d+6)=t+6 by omega,show t+6+8=t+14 by omega] at v
  have hit : double p d=true := by
    rw [h,a] at six
    rw [a,b] at eight
    simp [double,six.symm,eight.symm]
  rcases tile (f n) j jh with ⟨v,w⟩|⟨m,x,y,v⟩
  · change p=lead at v
    rw [v] at hit
    have z := (lead_hits ⟨d,by omega⟩).mp hit
    dsimp only at z
    unfold n at e
    omega
  change p=_ at v
  rw [v,silent _ _ _ _ (by omega)] at hit
  contradiction

def signature (f : Source) (i : Nibble) (t : Nat) :=
  micro f i t=5 ∧ micro f i (t+6)=5 ∧ micro f i (t+14)=5 ∧
    micro f i (t+20)=5 ∧ micro f i (t+28)=5

theorem signed (f : Source) (i : Nibble) (t : Nat) :
    signature f i t ↔ ∃n,t=867*n+14 ∧ state f i n=5 := by
  have head (n : Nat) : micro f i (867*n+14)=5 ↔ state f i n=5 := by
    have a := lead_read f i n 0 14 (by decide)
    simp only [Nat.add_zero,boundary] at a
    rw [a,test_lead]
  constructor
  · rintro ⟨t0,t6,t14,t20,t28⟩
    have l : t%51≤37 := by
      by_cases l : t%51≤37
      · exact l
      have q := double_at f i (t+14) t14 t20 t28 (by omega)
      omega
    rcases double_at f i t t0 t6 t14 l with z|z
    · refine ⟨t/867,by omega,?_⟩
      exact (head _).mp (by rwa [show 867*(t/867)+14=t by omega])
    have d := lead_read f i (t/867) 42 6 (by decide)
    rw [show 867*(t/867)+42=t+14 by omega,t14,show t+14+6=t+20 by omega,t20] at d
    exact False.elim (late d.symm)
  rintro ⟨n,rfl,h⟩
  have init := (head n).mpr h
  have hold (d : Nat) (a : d=14 ∨ d=28) (l : micro f i (867*n+d)=5) :
      micro f i (867*n+d+6)=5 ∧ micro f i (867*n+d+14)=5 := by
    have q := (lead_hits ⟨d,by omega⟩).mpr a
    simp only [double,Bool.and_eq_true,beq_iff_eq] at q
    have s := lead_read f i n d 6 (by omega)
    have r := lead_read f i n (d+6) 8 (by omega)
    rw [l,q.1] at s
    rw [←Nat.add_assoc,s,q.2] at r
    exact ⟨s,r⟩
  have a := hold 14 (by decide) init
  have b := hold 28 (by decide) a.2
  exact ⟨init,a.1,a.2,b.1,b.2⟩

end Rule30.TagRelay.Apex.Trio.Pilot
