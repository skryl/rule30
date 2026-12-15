import Rule30.WatchHeadCanalFourTable

/-! A four-tick moving return through five adjacent sites forces
a two-tick return at the second. Thirteen sites suffice to check
the implication with no assumptions on either infinite tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
open Fast (Clock)
open Ruler (frame)
open Packet
open Rule30.Plan.Packed (pack pack_bit pack_lt)

theorem half {x : Row} {d : Int} (h : ∀ i≥d, frame x 4 i=x i) :
    frame x 2 (d+1)=x (d+1) := by
  let z := Rule30.Plan.Packed.pack (fun j : Nat => x (d+↑j)) 13
  have l : z<8192 := pack_lt _ _
  have a : Has x d 13 z := by
    intro i w
    unfold z
    rw [pack_bit,decide_eq_true w,Bool.true_and]
  have q : ∀ i : Fin 5, (evolve z 4).testBit i.val=z.testBit i.val := by
    intro i
    rw [a.after (m:=5) 4 (by decide) i.val i.isLt,a i.val (by omega),
      show d+↑(4:Nat)+↑i.val=d+↑i.val+↑(4:Nat) by omega]
    exact h _ (by omega)
  have k := check ⟨z/128,by omega⟩ ⟨z%128,by omega⟩
  dsimp only at k
  rw [Nat.div_add_mod] at k
  specialize k q
  rw [a.after (m:=2) 2 (by decide) 1 (by decide),a 1 (by decide),Int.natCast_one,
    show d+↑(2:Nat)+1=d+1+↑(2:Nat) by omega] at k
  exact k

theorem shifted (c : Clock) (h : c.P=4) (t : Nat) (i : Int) (l : c.d<i) :
    frame c.x (t+2) i=frame c.x t i := by
  have q (j : Int) (m : c.d<j) : frame c.x 2 j=c.x j := by
    rw [show j=j-1+1 by omega]
    apply half
    rw [←h]
    exact fun k a => c.H k (by omega)
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.same (a:=i) (fun k g => q k (by omega)) _ _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Four
