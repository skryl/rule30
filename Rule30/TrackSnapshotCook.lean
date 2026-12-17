import Rule30.TrackSnapshotCookWord
import Rule30.TrackPairReadSnapshotWidth

/-! The extra live cell in the width encoding is far enough west to
produce both literal Cook words on every installation. Their shifted
copies recur together on the very same trajectory. -/
namespace Rule30.TrackSnapshotCook
open Cook (Marker)
open TrackPairRead (height)
open TrackPairRead.Snapshot
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (P)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable (p : CTS.Program) (w : Word)

/-- Separation is measured from the added one to the start of the old
Queue row. No assumption on the input or the table is needed. -/
theorem gap : Width.west p w + ↑(30*P p*height w.length : Nat) ≤ Queue.start p w := by
  have h : Queue.launch 0 w ≤ height w.length := by
    rw [Queue.formula,Nat.pow_zero,Nat.one_mul]
    exact Queue.bounded w
  have b := Nat.mul_le_mul_left (P p) h
  have e : Width.lead p w=16*(P p*height w.length) := Nat.mul_left_comm ..
  rw [Width.west,e,Queue.start,Queue.stamp,show (Queue.panel p).P=P p by rfl,Nat.mul_assoc]
  omega

theorem spacing : 960 ≤ 30*P p*height w.length := by
  have b := Nat.two_pow_pos ((Queue.data p).length+2-3)
  have a : 32≤P p := by
    change 32≤2*2^((Queue.data p).length+2-3)*2^4
    omega
  have c : 0<height w.length := Nat.two_pow_pos _
  exact Nat.le_trans (by omega : 960≤30*P p) (Nat.le_mul_of_pos_right _ c)

theorem eight (b : 8≤p.size) : 122880 ≤ 30*P p*height w.length := by
  have h : 8≤(Queue.data p).length := by
    rw [Queue.length]
    exact Nat.le_trans b (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have v := Nat.pow_le_pow_right (by decide : 0<2)
    (show 7 ≤ (Queue.data p).length+2-3 by omega)
  have a : 4096≤P p := by
    change 4096≤2*2^((Queue.data p).length+2-3)*2^4
    omega
  exact Nat.le_trans (by omega : 122880≤30*P p) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

/-- Every pixel strictly to the west of the original Queue light cone
agrees with the isolated single-one evolution. -/
theorem cone (t : Nat) (i : Int) (h : Width.west p w+i+↑t<Queue.start p w) :
    run ((Width.code p).row w) t (Width.west p w+i)=run single t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,Width.encoded,Width.padded,single]
    by_cases e : i=0
    · simp [e]
    rw [if_neg (by omega),Queue.encoded,Queue.outside _ _ _ (.inl (by omega)),
      decide_eq_false e]
  | succ t ih =>
    rw [run,run,step,step,Int.add_sub_assoc,Int.add_assoc,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem copy {m : Marker} {t : Nat} {i : Int} (a : m.present single t i)
    (h : i+↑t+↑m.word.length ≤ ↑(30*P p*height w.length : Nat)) :
    m.present ((Width.code p).row w) t (Width.west p w+i) := by
  intro k
  have := gap p w
  have u := m.short k
  change run ((Width.code p).row w) (t+m.dt k) (Width.west p w+i+↑(m.dx k)) =
    m.word.get k
  rw [Int.add_assoc,cone p w _ _ (by omega)]
  exact a k

/-- The independent enumeration only needs t≤739, i≤753 and length≤15. -/
theorem window (b : 8≤p.size) {m : Marker} {t : Nat} {i : Int}
    (a : m.present single t i) (h : i+↑t+↑m.word.length≤122880) :
    m.present ((Width.code p).row w) t (Width.west p w+i) :=
  copy p w a (by have := eight p w b;omega)

theorem both :
    spatial.present ((Width.code p).row w) 73 (Width.west p w+11) ∧
    temporal.present ((Width.code p).row w) 199 (Width.west p w+90) := by
  have := spacing p w
  exact ⟨copy p w row (by rw [show spatial.word.length=14 by rfl];omega),
    copy p w column (by rw [show temporal.word.length=15 by rfl];omega)⟩

theorem returns : Cook.Returns ((Width.code p).row w) 0 := by
  rw [Width.encoded]
  refine Cook.blank _ (Queue.stop p) ?_
  intro j l
  exact (Width.right p w 0).2 j (by omega)

def Often (m : Marker) (x : Row) :=
  ∀ cut : Nat, ∃ t i, cut<t ∧ m.present x t i

theorem late {m : Marker} {t : Nat} {i : Int} (a : m.present ((Width.code p).row w) t i) :
    Often m ((Width.code p).row w) := by
  obtain ⟨q,b,r⟩ := m.again (returns p w) (Nat.zero_le _) a
  intro cut
  exact ⟨_,_,by have := Nat.le_mul_of_pos_left (cut+1) b;omega,r (cut+1)⟩

/-- Both false positives recur with one common translation in space and
time. In particular a joint detector of their relative geometry fails. -/
theorem together :
    ∃ q : Nat, 0<q ∧ ∀ n : Nat,
      spatial.present ((Width.code p).row w) (73+q*n) (Width.west p w+11+↑(q*n:Nat)) ∧
      temporal.present ((Width.code p).row w) (199+q*n) (Width.west p w+90+↑(q*n:Nat)) := by
  obtain ⟨u,a,f⟩ := spatial.again (returns p w) (Nat.zero_le _) (both p w).1
  obtain ⟨v,b,g⟩ := temporal.again (returns p w) (Nat.zero_le _) (both p w).2
  refine ⟨u*v,Nat.mul_pos a b,fun n => ⟨?_,?_⟩⟩
  · rw [Nat.mul_assoc]
    exact f (v*n)
  rw [Nat.mul_comm u v,Nat.mul_assoc]
  exact g (u*n)

end Rule30.TrackSnapshotCook
