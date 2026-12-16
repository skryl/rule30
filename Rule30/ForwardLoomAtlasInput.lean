import Rule30.ForwardLoomAtlasTrial

/-! The finite installer reads only the raw input interval. It has no
argument for an expected answer. At a checkpoint the answers can also
be replaced independently and will still recur at every read time. -/
namespace Rule30.ForwardLoom.Atlas
open Braid.Scan

def clip (w : Nat → Bool) (n : Nat) (i : Nat) := if i≤n+2 then w i else false
def patch (w : Nat → Bool) (n : Nat) := finite (clip w n) n

variable {i n : Nat}

theorem inputOnly {u v : Nat → Bool} (h : ∀j,j≤n+2 → u j=v j) : patch u n=patch v n := by
  have e : clip u n=clip v n := by
    funext j
    unfold clip
    split
    · exact h _ (by omega)
    rfl
  rw [patch,patch,e]

theorem lengthOnly (w : Nat → Bool) (n : Nat) (j : Int) (h : j<ray n ∨ 17<j) :
    patch w n j=false := extent _ _ _ h

theorem raw (w : Nat → Bool) (l : i≤n) (m : Nat) :
    cell (patch w n) (time n m) i=value w i := by
  rw [patch,bounded _ l]
  simp only [value,clip,if_pos l,if_pos (show i≤n+2 by omega),if_pos (show i+1≤n+2 by omega),
    if_pos (show i+2≤n+2 by omega)]

theorem lift (v : Row) (j : Int) (l : i≤n) (m : Nat) :
    run (patch (fromSite v j) n) (time n m) (↑(time n m)+ray i)=step110 v (j+↑i) := by
  rw [show run _ _ _=_ from raw (fromSite v j) l m,value,step110]
  unfold fromSite
  congr 2 <;> omega

def write (v : Row) (x : Row) (n : Nat) : Row := fun j =>
  if ray n≤j ∧ j≤ray 0 then v j else x j

theorem renew (v : Row) (w : Nat → Bool) (l : i≤n) (m : Nat) :
    let y := Braid.view (run (patch w n) (stamp n)) (stamp n)
    cell (write v y n) (m*period (pick n)) i=v (ray i) := by
  intro y
  have b (j : Int) (h : 17<j) : write v y n j=false := by
    rw [write,if_neg (by unfold ray;omega)]
    have e := Cascade.ahead (patch w n) 17 (fun u z => lengthOnly _ _ _ (.inr z)) (stamp n)
      (17-j) (by omega)
    rw [Cascade.frame,show 17+↑(stamp n)-(17-j)=↑(stamp n)+j by omega] at e
    exact e
  have u := ordered l
  have f := ordered (show 0≤i by omega)
  have z := restore b l 0 m
  simp only [Nat.zero_add] at z
  rw [z,cell,run,Int.natCast_zero,Int.zero_add,write,if_pos (by unfold ray;omega)]

end Rule30.ForwardLoom.Atlas
