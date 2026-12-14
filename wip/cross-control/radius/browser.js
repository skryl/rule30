const initialBits = 0x485b7677420cc3c11a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c295a0663d8c19daf8f93c2bcfd9e3bea95e5b83c0b6daabab5d08b5e74d92557ca1457dc939173653de9cee290a64f03751957fce364e83c0ce76df51b400cdd5db9990e543ed74fe116eccd7db713be6f96f2bbc85425499e8b5bcda014f12fbf8ab97b01709a61c0a653fb70d6dda9b71716c543ba76e6dd84cf6ce7eb4d2013e51561257bb8b0fc25e73fa07132f74242a19348c2f3214b5e7e08a0cf5d7a04388f4b0a57b1d954b4a23c227360097b4dd86db38fdb9e8185683330b0247903c125de5cda6920e67577df45aa80370be0a6557d6fedd1ed82eec0745a0b43633552621680efb576a00632248b2a0fce5c7bab28e76b749c22823876515dc32ea16254b90321ce7c59e732d714936fc5b6ef3bb139e159b350f3bb2570f9bcd043f4627e2b97cf4839ac6f7caf16938eaf251227d2fd599f154965ef2233131d8ca8e832d67e60ce2deddc17b6a738554b8828d93d55315c88c7efd191b7725721668e3ddf35678bb87a2c59b06262499a25ea664dbf3957c20b25e20a8a493af6a86ed5520cbbd2ad49ef0d1fdccfbbbbc02cae15728cb20656dfe01b983bc53947bfb8475d4332d623c8389fefd56f3e352e714777d311a9a2911a0cbd040a9a760f5533e63f06a6a94ea43a15d54337ee3681da9d49c1cbb2bcacae76fb610c69df3ba5e619cd5f13eacfbf9a93bf0b46e8065384840c53096a9240b263ddab39416172d5963ba3c57e498f9945a0728ef94c6c6a1bec1d0c4a9a23bdb9bb59f2d66f023d722471b9e6d32dcae8e1ba67062e8403ea1c8badc5768b407be64e045205f8650571e1354bce9ba0d27f08d50aa4aeddc6a3a14f031c58dcb86914b53dd5117a34cd86e478997ad5d3983e8b566b12f4e3716a3ee3106ad871d07ba4994de24531f6b01f6218117a861f80ae406e1811a949d2b4867f7ed2c9ef9bc356eda47acdbd3adf5dcaa2d556b906eee3f1d959df2a7e885f333d344e6501e538b36a006112618b9c3e551e8529e3978df6054f633aea7ea19d374d3314b4316c6b5d62561d24ae3daf8635feaf8618658599ad2655f8f67413b560446e74ba241514a5eaadefc74ad79f51eb9234303ed7984fd65cb7874cc9c4965f327acfb53f02c1f1dec646f5bacab4b6n
const secondBits = 0x1216dd9dd08330f0469c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde15b6277f93326c9efaec8bfcd34a4f4eb7b6929eb9b645463f8e84a663e0d1a42f721ecf5aa895e87e63059a283f239d0d2925f13e4e8aefc3252f681e22320c87c84869cd00fcf338008e1d258c3ab49b9feeeffff2da69ec919a03d3d15a3552ef5a7c93040982b12b6091aa81df2e98d3f8578b7f39ff912b8547e000baf67ef364699441b3bd1cf534e0027f4c01437f5b37f980a762dab6e1763184f13430b04d6f2d08899977f19b32d095d088cc8ea029da9199d5ac9cc0affc62d41b5d161225af553ddb9dfcf8358764d8810c892f9e5b8e281bb3b0439aeed966af0ab219451af5bd084cc68c95735f9b40ed4514206af9f8c77dadcef0ee476cbb5ed91728803d046b6ee61fd6a3acb3bf5385e64338262de6c9615045b1265838985f35e35b460e99c151b6fef0f94542c2977b8d02d98f48d36ee445298ae467a700b7d993260c8b2a34e2e57ca6ca3640fc337d859f593c5868a752b077e6bc05ef374aa7f0f72f718d70e079bb1ae2cfe6d3f7a0ce48bd866dd41807ff3940d78b311b34b8a67ea1ac328a0f4285a3902a95937e8e6263c8c269b598b50dacf3c0240ad4752f14d79baf1354fdc6eb08590ca884939dd79fee078523687375db02824c025c584d259c91af1750b3a537ef56bdda7391a7f2d99a32e811c6649e45a7fb9ed56bed4cff9cd5a64b8beacb4c719d568n
const assert = require('node:assert/strict')
for (let i=0; i<16; ++i) {
 const p=(i>>3)&1, q=(i>>2)&1, a=(i>>1)&1,b=i&1
 for (let choice of [null,0,1]) {
const word = 145606n ^ BigInt(p) ^ (4106n*BigInt(q))
           ^ (1664n*BigInt(a)) ^ (16384n*BigInt(b))
let row = initialBits | (word << 6810n)
let t = 0
const at = j => Number((row >> BigInt(6809-t+j)) & 1n)
function advance() {
  row ^= (row >> 1n) | (row >> 2n)
  t++
}
function setRecord(c) {
  if (t !== 1393) throw Error("record tick")
  row ^= BigInt(at(43) ^ Number(c)) << BigInt(6809-t+43)
}
const mask = (1n << 2304n)-1n
function fires(late, bit) {
  const head = late ? secondBits >> 2237n : initialBits >> 4507n
  const target = (head & (mask >> 1n)) | (BigInt(bit) << 2303n)
  return ((row >> BigInt(4507-t)) & mask) === target
}

   let c=choice==null ? 1-(p|q) : choice
   while (t<=3729) {
    if (t===1393) {
     assert.equal(at(43),1-(p|q)); assert.equal(at(1404),a); assert.equal(at(1408),b)
     if (choice!=null) setRecord(choice)
    }
    if (t===2181 && !c) assert.equal(at(58),a)
    if (t===3036 && c) assert.equal(at(30),b)
    if (t===3729 && c) assert.equal(at(1),1-b)
    if (t===2594 && !c) assert.equal(at(1),1-a)
    if (choice==null) {
      for (let late of [false,true]) for (let bit of [0,1])
       assert.equal(fires(late,bit), (t%2270===(late ? 811:0))&&(at(1)===bit))
    }
    advance()
   }
 }
}
console.log("Browser examples passed.")
