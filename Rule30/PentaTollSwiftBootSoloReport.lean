import Rule30.PentaTollSwiftBootSoloFIFO
import Rule30.PentaTollSwiftBootEastMemory

/-! Finite survey of eight correction sites. The raw table is an
explicit hypothesis. The nonrepetition of the full eastern state
holds for every input, independently of that table. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open Rule30.Plan.Packed (pack pack_lt pack_bit)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def octet (m : Nat) := List.ofFn (fun i : Fin 8 => m.testBit i.val)
def Survey :=
  (∀m,m<256 → ∀c,Scan (octet m) c 6 ↔ c=true ∧ (m=79 ∨ m=207)) ∧
  ∀m,m<256 → ∀c,¬Scan (octet m) c 7

theorem covers (w : List Bool) (l : w.length=8) : ∃m,m<256 ∧ octet m=w := by
  let f := fun i : Nat => (w[i]?).getD false
  refine ⟨pack f 8,pack_lt _ _,?_⟩
  apply List.ext_getElem
  · rw [octet,List.length_ofFn,l]
  intro i _ r
  simp only [octet,List.getElem_ofFn,pack_bit,decide_eq_true (show i<8 by omega),Bool.true_and]
  unfold f
  rw [List.getElem?_eq_getElem r]
  rfl

theorem Paired.prefix {w : List Bool} {c : Bool} {n : Nat}
    (h : Paired w c n) (k : Nat) (l : k≤n) : Paired w c k :=
  fun b => ⟨(h b).1,fun j u => (h b).2 j (by omega)⟩

theorem Survey.classify (h : Survey) (w : List Bool) (l : w.length=8) (c : Bool) (n : Nat)
    (k : 6≤n) :
    Paired w c n ↔ n=6 ∧ c=true ∧ (w=octet 79 ∨ w=octet 207) := by
  constructor
  · intro s
    obtain ⟨m,r,rfl⟩ := covers w l
    have a := (h.1 m r c).mp ((scan_iff _ _ _).mpr (s.prefix 6 k))
    have g : ¬7≤n := fun u => h.2 m r c ((scan_iff _ _ _).mpr (s.prefix 7 u))
    exact ⟨by omega,a.1,a.2.imp (congrArg octet) (congrArg octet)⟩
  rintro ⟨rfl,rfl,rfl|rfl⟩
  · exact (scan_iff _ _ _).mp ((h.1 79 (by decide) true).mpr ⟨rfl,.inl rfl⟩)
  exact (scan_iff _ _ _).mp ((h.1 207 (by decide) true).mpr ⟨rfl,.inr rfl⟩)

theorem Survey.rotations (h : Survey) (m : Nat) (l : m=79 ∨ m=207) (b : Bool)
    (j : Nat) (u : j≤3) : queue (raw b (octet m)) 2 (2*j)=[b,true] := by
  have p := (scan_iff _ _ _).mp ((h.1 m (by omega) true).mpr ⟨rfl,l⟩)
  have f := (p b).2.known (by decide) (2*j) (by omega)
  change queue (raw b (octet m)) 2 (2*j)=[seen (raw b (octet m)) (2*j),
    seen (raw b (octet m)) (2*j+1)] at f
  rw [p.read b _ (by omega),p.read b (2*j+1) (by omega),if_pos (by omega),
    if_neg (by omega)] at f
  exact f

theorem never (b : Bool) (w : List Bool) (j k : Nat) (l : j<k) :
    Attach.east (run (raw b w) (69537*j))≠Attach.east (run (raw b w) (69537*k)) := by
  rw [raw,Profile.raw,standard.installed,standard.closed.orbit,standard.closed.orbit,Attach.extract,Attach.extract]
  exact standard.closed.never (by decide) b w j k l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
