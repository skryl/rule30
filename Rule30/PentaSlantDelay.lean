import Rule30.PentaSlantVisits
import Rule30.PentaSlantMemory

/-! On the first field, an active frame writes three more symbols
and costs 170 more ticks. On the second field it costs 170 fewer.
The times concern departures inside the physical array. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance
set_option Elab.async false

theorem pointer (p q tail : Word) :
    let w := input p q++tail
    address w (p.length+q.length)=w.length+3*(p.count true+q.count true) := by
  dsimp only
  rw [address,dataPrefix,List.length_append,List.length_append,amount,amount,
    List.length_append,size]
  omega

theorem westAddress (p s r : Word) :
    address (input (p++s) r) p.length=
      (input (p++s) r).length+3*p.count true := by
  have h := pointer p [] (input s r)
  have e : input p []++input s r=input (p++s) r := by
    simp [input,field,List.flatMap_append]
  simpa only [e,List.length_nil,Nat.add_zero,List.count_nil] using h

theorem eastAddress (l p s : Word) :
    address (input l (p++s)) (l.length+p.length)=
      (input l (p++s)).length+3*(l.count true+p.count true) := by
  have h := pointer l p (field true s)
  have e : input l p++field true s=input l (p++s) := by
    simp [input,field,List.flatMap_append]
  rwa [e] at h

theorem westWait (p s r : Word) :
    let l := p++s
    let u := lead (l.length+r.length)
    let w := input l r
    3*release (u++p) + 170*w.length =
      3*(release u+7140*p.length) + 170*address w p.length := by
  dsimp only
  rw [westAddress,release,release,crossing,crossing,List.count_append,List.length_append]
  omega

theorem eastWait (l p s : Word) :
    let r := p++s
    let u := lead (l.length+r.length)
    let w := input l r
    3*release (u++(l++p.map (!·))) + 170*address w (l.length+p.length) =
      3*(release (u++l)+7310*p.length)+170*address w l.length := by
  dsimp only
  have a := westAddress l [] (p++s)
  rw [List.append_nil] at a
  rw [eastAddress,a,release,release,crossing,crossing,
    List.count_append,List.count_append,List.count_append,List.length_append,
    List.length_append,List.length_append,List.length_map]
  simp only [List.length_append]
  have e := Curtain.counts p
  omega

theorem advance (u p : Word) (b : Bool) :
    release (u++(p++[b]))=release (u++p)+7140+170*b.toNat := by
  rw [←List.append_assoc,release,release,crossing,crossing,List.length_append,List.count_append]
  cases b <;> simp <;> omega

end Rule30.Penta.Slant
