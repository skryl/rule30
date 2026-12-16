import Rule30.PentaPostList

/-! For any fixed sparse schedule and any predetermined polarities
there is a single report stream that every periodic western
preparation misses arbitrarily late, even though each finite
prefix is realizable with blank tails. -/
namespace Rule30.Penta.Post
namespace Sparse
set_option Elab.async false

def outcome (clock : Nat → Nat) (mask : Signal → Signal) (x : Row) : Signal :=
  fun n => trace x (clock n) ^^ mask (trace x) (clock n)

def diagonal (clock : Nat → Nat) (mask : Signal → Signal) : Signal :=
  fun n => !outcome clock mask (trial (split n).2) n

variable (clock : Nat → Nat) (mask : Signal → Signal) {x : Row}

theorem misses (a : Clear x) (f : Periodic x) (cut : Nat) :
    ∃n, cut≤n ∧ outcome clock mask x n ≠ diagonal clock mask n := by
  obtain ⟨n,e,u⟩ := covers a f cut
  refine ⟨n,e,?_⟩
  rw [diagonal,u]
  exact (by decide : ∀ b : Bool,b≠ !b) _

theorem necessary (a : Clear x) (cut : Nat)
    (h : ∀n≥cut,outcome clock mask x n = diagonal clock mask n) :
    ¬Periodic x := by
  intro f
  obtain ⟨n,e,g⟩ := misses clock mask a f cut
  exact g (h n e)

theorem periodic_finite (f : Bounded x) : Periodic x := by
  obtain ⟨n,h⟩ := f
  exact ⟨n,1,by decide,fun d a => by rw [h _ (by omega),h _ a]⟩

theorem optimal (e : Ordered clock) (a : Prior mask) (free : Signal) :
    let r := diagonal clock mask
    let y := setup clock mask r free
    Clear y ∧ outcome clock mask y=r ∧ ¬Periodic y ∧
      (∀d,due clock d=false → y (-↑d)=free d) ∧
      ∀n, ∃z, Clear z ∧ Bounded z ∧ ∀i<n,outcome clock mask z i=r i := by
  let r := diagonal clock mask
  have f : Clear (setup clock mask r free) := blank _
  have q : outcome clock mask (setup clock mask r free)=r :=
    funext fun i => reports e a r free i
  refine ⟨f,q,necessary clock mask f 0 (fun i _ => congrFun q i),
    independent a r free clock,?_⟩
  intro n
  refine ⟨patch (column clock mask r free) (clock n),patch_clear _ _,patch_small _ _,?_⟩
  exact fun i l => finite_reports e a r free _ i (e l)

end Sparse
end Rule30.Penta.Post
