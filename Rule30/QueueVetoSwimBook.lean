import Rule30.QueueVetoSurfTap

/-! When the compact reader writes new blocks, allow arbitrary
new mask values. The existing queue prefix retains its own
masks. This will let us change the actual later timestamps. -/
namespace Rule30.QueueVeto.Swim
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Surf

def extend (M N : Key) (e : Nat) : Key := fun i => if i<e then M i else N i

theorem replaceMasks (p : CTS.Program) (A : View) (M : Key) (k : Nat) (b : Bool) (w : Word)
    (h : Needle.head A k (Needle.book M k (b::w))=b) :
    let e := k+(b::w).length
    let v := Veil.issue p k b
    let B := extend M (A (Needle.due k (e+v.length))) e
    Needle.advance p A k (Needle.book M k (b::w))=
      Needle.book B (k+1) (w++v) := by
  let e := k+(b::w).length
  let v := Veil.issue p k b
  let N := A (Needle.due k (e+v.length))
  let B := extend M N e
  have s : e=k+1+w.length := by unfold e;simp;omega
  have f : Needle.pack B (k+1) w=Needle.pack M (k+1) w :=
    Needle.pack_eq _ _ (fun i _ l => if_pos (by omega))
  have g : Needle.pack B e v=Needle.pack N e v :=
    Needle.pack_eq _ _ (fun i l _ => if_neg (by omega))
  rw [Needle.advance,Needle.write,h,Needle.retained]
  change (⟨e+v.length,Needle.base (k+1) (e+v.length)+
    (Needle.pack M (k+1) w+Needle.pack N e v)⟩ : Stamp)=
    ⟨k+1+(w++v).length,Needle.base (k+1) (k+1+(w++v).length)+Needle.pack B (k+1) (w++v)⟩
  rw [Needle.pack_append,List.length_append,←Nat.add_assoc (k+1) w.length v.length,
    ←s,f,g]

theorem reveal (A : View) (M : Key) (k : Nat) (b : Bool) (w : Word)
    (p : Counts A (k+1)) (s : M k=A 0 k) :
    Needle.head A k (Needle.book M k (b::w))=b := by
  let t := Needle.base k (k+(b::w).length)+Needle.pack M (k+1) w
  have e : 2^(k+1) ∣ t := Nat.dvd_add
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by simp : k+1≤k+(b::w).length))
      (Nat.dvd_mul_left _ _)) (Needle.compact ..).1
  have u := p k (by omega) t e
  rw [Needle.head,Needle.book,Needle.pack,s]
  dsimp only
  by_cases g : b=A 0 k
  · rw [if_pos g,Nat.zero_add]
    exact u.1.trans g.symm
  rw [if_neg g,Nat.add_comm (2^k),←Nat.add_assoc]
  exact u.2.trans (Bool.eq_not_of_ne g).symm

theorem delay (M : Key) (k E : Nat) (q : Word) (g : 4≤k) (l : E≤k+q.length) :
    7*2^E+2^E≤(Needle.book M k q).date := by
  have f := Nat.mul_le_mul (by omega : 8≤2*k)
    (Nat.pow_le_pow_right (by decide : 0<2) l)
  refine Nat.le_trans ?_ (Nat.le_trans f (Nat.le_add_right ..))
  omega

end Rule30.QueueVeto.Swim
