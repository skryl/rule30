import Rule30.DoublePortCheckpoint
import Rule30.DoublePortRecord

/-!
A moving two-counter reader of arbitrary precision. The one finite
seed installs a table and an initial natural number C, with A=B=0.
The reader needs neither of these data nor a timestamp. It recovers
the current state modulo any requested power of two large enough
to hold the original C. This construction uses blank tails.
-/
namespace Rule30.Double.Depth
open Ruler Rotor.Front.Pair.Compass
open Switch (Strip)
open Mask (Table)
open Bell.Port (Lane)

private def binary (c : Nat) := List.ofFn fun i : Fin (c.log2+1) => c.testBit i.val

def message (m : Table) (c : Nat) := List.ofFn m ++ binary c

def readTable (w : List Bool) : Table := fun i => w[i.val]?.getD false
def readStart (w : List Bool) := Watched.pack (w.drop 16)

theorem read_table (m : Table) (c : Nat) : readTable (message m c)=m := by
  funext i
  have h : i.val<(List.ofFn m).length := by rw [List.length_ofFn];exact i.isLt
  rw [readTable,message,List.getElem?_append_left h,List.getElem?_eq_getElem h,
    List.getElem_ofFn]
  rfl

theorem read_start (m : Table) (c : Nat) : readStart (message m c)=c := by
  have e := List.drop_left (l₁:=List.ofFn m) (l₂:=binary c)
  rw [List.length_ofFn] at e
  rw [readStart,message,e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Watched.pack_bit]
  by_cases h : i<c.log2+1
  · rw [List.getElem?_eq_getElem (by simpa [binary] using h)]
    simp only [binary,List.getElem_ofFn,Option.getD_some]
  rw [List.getElem?_eq_none (by simp [binary];omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : c.log2+1≤i)))]
  rfl

theorem fits (m : Table) {c k : Nat} (e : c<4*2^k) : (message m c).length≤18+k := by
  have h : c.log2<2+k := by
    by_cases a : c=0
    · simp [a];omega
    rw [Nat.log2_lt a,Nat.pow_add]
    exact e
  simp [message,binary]
  omega

def controller (m : Table) (c : Nat) : Lane :=
  ⟨0,4096,fun i => if i<0 then false else (Wide.code m (start c)).testBit i.toNat⟩

def board (m : Table) (c : Nat) := record (controller m c) (message m c)
def seed (m : Table) (c : Nat) := (board m c).x

private theorem init (m : Table) (c : Nat) :
    Strip (controller m c).x 0 (Wide.code m (start c)) := by
  intro i
  simp [controller]

theorem ready (m : Table) (c : Nat) : (controller m c).Ready := by
  refine ⟨?_,by change 4096%2=0;decide,?_⟩
  · intro i l
    change 0≤i at l
    have u := (init m c).after 4096 i.toNat
    rw [Wide.code_period,← init m c,Int.toNat_of_nonneg l,Int.zero_add] at u
    exact u
  intro i l
  change i<0 at l
  simp [controller,l]

theorem initial (m : Table) (c : Nat) : Strip (seed m c) 0 (Wide.code m (start c)) := by
  intro i
  exact (recorded _ _ _ (by change 0≤0+(i:Int);omega)).trans (init m c i)

theorem bounded (m : Table) {c k : Nat} (e : c<4*2^k) :
    (∀ i< -(↑(budget (18+k)):Int), seed m c i=false) ∧
    (∀ i>(29:Int), seed m c i=false) := by
  have h := meter (ready m c) rfl rfl _ (fits m e)
  obtain ⟨a,u,g⟩ := h.edge
  refine ⟨fun i p => g.2 i (by omega),?_⟩
  intro i l
  obtain ⟨v,rfl⟩ : ∃ v : Nat, i=0+(v:Int) := ⟨i.toNat,by omega⟩
  rw [initial]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Wide.lead m (start c)).2
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

/-- All physical launches keep both second digits and their borrows. -/
theorem port (m : Table) (c n : Nat) :
    Strip (frame (seed m c) (64*n)) 0 (Wide.code m (Mask.atTime m (start c) n)) :=
  running _ _ (initial m c) n

/-- Inspect one current row and its own future. The precision is k+2
bits of each register. No copy of the installed seed is used. -/
def decode (x : Row) (k : Nat) : Table × State :=
  let d := 64*wait x
  let y := frame x d
  let w := scan y (18+k)
  let m := readTable w
  let lag := d+align y (budget (18+k)) 4096 k
  (m,residue k (Mask.atTime m (start (readStart w)) (-↑(lag/64))))

private theorem age (m : Table) (c n k d : Nat) (u : 4096*2^k ∣ 64*n+d) :
    residue k (Mask.atTime m (start c) (-↑(d/64))) =
      residue k (Mask.atTime m (start c) n) := by
  obtain ⟨q,l⟩ := u
  have v : (n:Int)= -↑(d/64:Nat)+↑(64*2^k:Nat)*(q:Int) := by
    rw [← Int.natCast_mul,Nat.mul_assoc]
    rw [Nat.mul_assoc] at l
    omega
  exact (residue_blocks m (start c) k _ q).symm.trans (by rw [← v])

theorem recover (m : Table) {c k : Nat} (e : c<4*2^k) (n : Nat) :
    decode (frame (seed m c) (64*n)) k =
      (m,residue k (Mask.atTime m (start c) n)) := by
  let d := 64*wait (frame (seed m c) (64*n))
  let t := 64*n+d
  have a : 4096 ∣ t := wait_dvd _ _ (initial m c) n
  have s : scan (frame (seed m c) t) (18+k)=message m c :=
    scan_record (ready m c) rfl rfl _ (fits m e) a
  have u : Meter (seed m c) (budget (18+k)) := meter (ready m c) rfl rfl _ (fits m e)
  have b := aligned u (by decide : 0<4096) (Nat.dvd_refl _) t k a
  unfold t at b
  rw [Nat.add_assoc] at b
  rw [decode,← add,s,read_table,read_start]
  exact congrArg (Prod.mk m) (age m c n k _ b)

end Rule30.Double.Depth
